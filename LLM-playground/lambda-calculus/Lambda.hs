{-# LANGUAGE BangPatterns #-}
-- | lambda: a playground for the untyped lambda calculus.
--
-- Distilled from the Jebus interpreter (https://github.com/zoep/jebus/tree/master, 2013). 
-- no types and no built-in operators. A program is a lambda term with some sugar (let, numerals, pairs)
-- and may use the prelude below. See README.md.
module Main (main) where

import Control.Monad (when)
import Data.Char (isAlpha, isAlphaNum, isDigit)
import System.Environment (getArgs)
import System.Exit (exitFailure, exitSuccess)
import System.IO
import Text.Parsec
import Text.Parsec.Language (emptyDef)
import Text.Parsec.String (Parser)
import qualified Text.Parsec.Token as Tok

--------------------------------------------------------------------------------
-- Terms

data Term = Var !String | Lam !String !Term | App !Term !Term

-- | The Church numeral n: \f. \x. f (f ... (f x)), with n applications of f.
church :: Int -> Term
church n = Lam "f" (Lam "x" (iterate (App (Var "f")) (Var "x") !! n))

-- | The Church pair (a, b): \s. s a b, where s does not capture anything.
pair :: Term -> Term -> Term
pair a b = Lam s (App (App (Var s) a) b)
  where s = fresh "s" (freeVars a ++ freeVars b)

freeVars :: Term -> [String]
freeVars (Var x)   = [x]
freeVars (Lam x b) = filter (/= x) (freeVars b)
freeVars (App f a) = freeVars f ++ freeVars a

isFree :: String -> Term -> Bool
isFree x (Var y)   = x == y
isFree x (Lam y b) = x /= y && isFree x b
isFree x (App f a) = isFree x f || isFree x a

-- | The first of x, x', x'', ... that is not in the list.
fresh :: String -> [String] -> String
fresh x avoid = head [y | y <- iterate (++ "'") x, y `notElem` avoid]

-- | subst x s t is t[x := s]: replace the free occurrences of x in t by s,
-- renaming bound variables of t that would capture free variables of s.
subst :: String -> Term -> Term -> Term
subst x s t@(Var y)
  | x == y    = s
  | otherwise = t
subst x s (App f a) = App (subst x s f) (subst x s a)
subst x s t@(Lam y b)
  | x == y                     = t
  | isFree y s && isFree x b   = Lam y' (subst x s (subst y (Var y') b))
  | otherwise                  = Lam y (subst x s b)
  where y' = fresh y (freeVars s ++ freeVars b)

--------------------------------------------------------------------------------
-- Evaluation strategies: one beta reduction, or Nothing if there is no redex
-- the strategy is allowed to contract.

-- The four strategies form a square: outermost or innermost, and with or
-- without reduction under lambdas.

-- | Leftmost-outermost: contract a redex as soon as it appears, passing the
-- argument unevaluated. With underLambdas = True this is normal order, which
-- finds the normal form whenever one exists; with False it is call-by-name,
-- which stops at a lambda and never looks inside it.
outermost :: Bool -> Term -> Maybe Term
outermost underLambdas = go
  where
    go (App (Lam x b) a) = Just (subst x a b)
    go (App f a) = case go f of
      Just f' -> Just (App f' a)
      Nothing -> App f <$> go a
    go (Lam x b) | underLambdas = Lam x <$> go b
    go _ = Nothing

-- | Leftmost-innermost: reduce the function, then the argument, then contract.
-- With underLambdas = True this is applicative order (it computes normal
-- forms); with False it is call-by-value, which stops at a lambda and never
-- looks inside it.
innermost :: Bool -> Term -> Maybe Term
innermost underLambdas = go
  where
    go (Lam x b) | underLambdas = Lam x <$> go b
    go (App f a) = case go f of
      Just f' -> Just (App f' a)
      Nothing -> case go a of
        Just a' -> Just (App f a')
        Nothing -> case f of
          Lam x b -> Just (subst x a b)
          _       -> Nothing
    go _ = Nothing

--------------------------------------------------------------------------------
-- Printing

pretty :: Term -> String
pretty t = go 0 t ""
  where
    go :: Int -> Term -> ShowS
    go _ (Var x)   = showString x
    go p (Lam x b) = showParen (p > 0) (showString ("\\" ++ x ++ " . ") . go 0 b)
    go p (App f a) = showParen (p > 1) (go 1 f . showChar ' ' . go 2 a)

-- | Read a term back as a numeral, a boolean or a pair of those, if it is one.
decode :: Term -> Maybe String
decode (Lam f (Lam x body))
  | f /= x, Just n <- applications body = Just (show n)
  where
    applications (Var y) | y == x = Just (0 :: Int)
    applications (App (Var g) r) | g == f = (+ 1) <$> applications r
    applications _ = Nothing
decode (Lam x (Lam y (Var z)))
  | z == x, x /= y = Just "true"
decode (Lam s (App (App (Var s') a) b))
  | s == s', not (isFree s a), not (isFree s b) = do
      a' <- decode a
      b' <- decode b
      Just ("(" ++ a' ++ ", " ++ b' ++ ")")
decode _ = Nothing

--------------------------------------------------------------------------------
-- Parsing
--
--   e ::= x | \x1 ... xn. e | e e | let x = e in e | n | (e, e) | (e)
--
-- \ can also be written λ. Comments: -- to the end of the line, or {- ... -}.

lexer :: Tok.TokenParser ()
lexer = Tok.makeTokenParser emptyDef
  { Tok.commentLine    = "--"
  , Tok.commentStart   = "{-"
  , Tok.commentEnd     = "-}"
  , Tok.nestedComments = True
  , Tok.identStart     = satisfy (\c -> isAlpha c && c /= 'λ')
  , Tok.identLetter    = satisfy (\c -> (isAlphaNum c && c /= 'λ') || c `elem` "_'")
  , Tok.reservedNames  = ["let", "in"]
  }

program :: Parser Term
program = Tok.whiteSpace lexer *> expr <* eof

expr :: Parser Term
expr = foldl1 App <$> many1 atom

atom :: Parser Term
atom = (lambda <|> letIn <|> variable <|> numeral <|> parens) <?> "a term"
  where
    symbol = Tok.symbol lexer
    identifier = Tok.identifier lexer
    lambda = do
      _ <- symbol "\\" <|> symbol "λ"
      xs <- many1 identifier
      _ <- symbol "."
      body <- expr
      return (foldr Lam body xs)
    letIn = do
      Tok.reserved lexer "let"
      x <- identifier
      _ <- symbol "="
      e1 <- expr
      Tok.reserved lexer "in"
      e2 <- expr
      return (App (Lam x e2) e1)      -- let x = e1 in e2  is  (\x. e2) e1
    variable = Var <$> identifier
    numeral = church . fromInteger <$> Tok.natural lexer
    parens = do
      _ <- symbol "("
      e1 <- expr
      (symbol ")" >> return e1)
        <|> (symbol "," *> (pair e1 <$> expr) <* symbol ")")

--------------------------------------------------------------------------------
-- The prelude: definitions every program can use (and redefine).

prelude :: [(String, Term)]
prelude = foldl define [] definitions
  where
    define env (name, src) =
      env ++ [(name, withDefs env (either (error . show) id (parse program name src)))]
    definitions =
      [ ("true",   "\\x y. x")
      , ("false",  "\\x y. y")
      , ("not",    "\\b. b false true")
      , ("fst",    "\\p. p true")
      , ("snd",    "\\p. p false")
      , ("succ",   "\\n f x. f (n f x)")
      , ("plus",   "\\m n f x. m f (n f x)")
      , ("mult",   "\\m n f. m (n f)")
      , ("pred",   "\\n. snd (n (\\p. (succ (fst p), fst p)) (0, 0))")
      , ("sub",    "\\m n. n pred m")
      , ("iszero", "\\n. n (\\x. false) true")
      ]

-- | Substitute the (closed) definitions for the names they define, where those
-- names occur free.
withDefs :: [(String, Term)] -> Term -> Term
withDefs defs t = foldr use t defs
  where use (name, def) acc = if isFree name acc then subst name def acc else acc

--------------------------------------------------------------------------------
-- Command line

data Strategy = Normal | Applicative | CallByName | CallByValue

data Options = Options
  { optStrategy :: Strategy
  , optTrace    :: Bool
  , optLimit    :: Int
  , optFile     :: Maybe FilePath
  }

usage :: String
usage = unlines
  [ "usage: lambda [--normal | --applicative | --cbn | --cbv] [--trace] [--limit N] [FILE]"
  , ""
  , "Evaluates the program in FILE (or standard input) and prints the result."
  , "  --normal       normal order: leftmost-outermost, also under lambdas (default)"
  , "  --applicative  applicative order: leftmost-innermost, also under lambdas"
  , "  --cbn          call-by-name: leftmost-outermost, never under a lambda"
  , "  --cbv          call-by-value: leftmost-innermost, never under a lambda"
  , "  -t, --trace    print the term after every beta reduction"
  , "  --limit N      give up after N beta reductions (default 10000)"
  ]

parseArgs :: [String] -> Either String Options
parseArgs = go (Options Normal False 10000 Nothing)
  where
    go o [] = Right o
    go o (a : rest) = case a of
      "--normal"      -> go o { optStrategy = Normal } rest
      "--applicative" -> go o { optStrategy = Applicative } rest
      "--cbn"         -> go o { optStrategy = CallByName } rest
      "--cbv"         -> go o { optStrategy = CallByValue } rest
      "-t"            -> go o { optTrace = True } rest
      "--trace"       -> go o { optTrace = True } rest
      "--limit"
        | (n : rest') <- rest, not (null n), all isDigit n -> go o { optLimit = read n } rest'
      "-h"            -> Left ""
      "--help"        -> Left ""
      ('-' : _)       -> Left ("lambda: unknown option " ++ a)
      _ | Nothing <- optFile o -> go o { optFile = Just a } rest
        | otherwise            -> Left "lambda: more than one input file"

main :: IO ()
main = do
  hSetEncoding stdout utf8
  args <- getArgs
  opts <- case parseArgs args of
    Right o -> return o
    Left "" -> putStr usage >> exitSuccess
    Left err -> hPutStr stderr (err ++ "\n\n" ++ usage) >> exitFailure
  src <- case optFile opts of
    Nothing -> hSetEncoding stdin utf8 >> getContents
    Just f -> do
      h <- openFile f ReadMode
      hSetEncoding h utf8
      hGetContents h
  case parse program (maybe "<stdin>" id (optFile opts)) src of
    Left err -> hPutStrLn stderr (show err) >> exitFailure
    Right t  -> run opts (withDefs prelude t)

run :: Options -> Term -> IO ()
run opts = loop 0
  where
    next = case optStrategy opts of
      Normal      -> outermost True
      Applicative -> innermost True
      CallByName  -> outermost False
      CallByValue -> innermost False
    loop :: Int -> Term -> IO ()
    loop !n t = case next t of
      Nothing -> do
        putStrLn (pretty t)
        case decode t of
          Just "0" -> putStrLn "-- = 0 (= false)"
          Just d   -> putStrLn ("-- = " ++ d)
          Nothing  -> return ()
        putStrLn ("-- " ++ reductions n)
      Just t'
        | n >= optLimit opts -> do
            when (optTrace opts) (putStrLn (pretty t ++ " =>"))
            putStrLn ("-- stopped after " ++ reductions n ++ " (use --limit N to allow more)")
        | otherwise -> do
            when (optTrace opts) (putStrLn (pretty t ++ " =>"))
            loop (n + 1) t'
    reductions 1 = "1 beta reduction"
    reductions k = show k ++ " beta reductions"
