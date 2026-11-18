# Lambda calculus playground

`lambda` evaluates terms of the untyped lambda calculus one beta reduction at a
time. It is a distilled version of the Jebus interpreter (2013): the type system
and the built-in operators are gone, so fixpoint combinators such as Y can be
written directly.

## Build and run

    cabal install                       # puts lambda in ~/.cabal/bin
    lambda examples/church.lam
    lambda --trace examples/church.lam

Without installing, use `cabal run -v0 lambda --` in place of `lambda`. It
needs nothing beyond GHC (`base` and `parsec` ship with it), so
`ghc -O Lambda.hs -o lambda` works too.

## Language

| Syntax | Meaning |
|---|---|
| `x` | variable; free variables are allowed and stay symbolic |
| `\x. e`, `\x y. e`, `λx. e` | abstraction |
| `e1 e2` | application, left associative |
| `let x = e1 in e2` | `(\x. e2) e1` |
| `3` | Church numeral `\f. \x. f (f (f x))` |
| `(e1, e2)` | Church pair `\s. s e1 e2` |
| `-- ...`, `{- ... -}` | comments |

Every program can use the prelude. A variable or `let` with the same name
hides the prelude definition.

    true   = \x y. x                    fst  = \p. p true
    false  = \x y. y                    snd  = \p. p false
    not    = \b. b false true           succ = \n f x. f (n f x)
    iszero = \n. n (\x. false) true     plus = \m n f x. m f (n f x)
    pred   = \n. snd (n (\p. (succ (fst p), fst p)) (0, 0))
    sub    = \m n. n pred m             mult = \m n f. m (n f)

## Evaluation

| Flag | Strategy |
|---|---|
| `--normal` (default) | normal order: leftmost-outermost, also under λ; finds the normal form whenever there is one |
| `--applicative` | applicative order: leftmost-innermost, also under λ |
| `--cbn` | call-by-name: leftmost-outermost, never under λ; arguments are passed unevaluated |
| `--cbv` | call-by-value: leftmost-innermost, never under λ; arguments are evaluated first |

The four form a square: outermost or innermost, and with or without reduction
under λ.

`--trace` prints the term after every reduction, and `--limit N` gives up after
N reductions (default 10000). The result is followed by its reading as a
numeral, boolean or pair, when it is one, and the number of reductions:

    $ lambda examples/loop.lam
    \f . \x . f (f (f ( ... (f x) ... )))
    -- = 24
    -- 1029 beta reductions

Under `--cbn` and `--cbv` a result can still contain redexes under a λ. Apply
it to free variables to see it, as in `fact 4 f x`. Both strategies reduce the
arguments of a free variable, as in `f M`. For call-by-value that is part of
the strategy; textbook call-by-name stops at `f M` (weak head normal form), and
`lambda` goes on so that such results are readable.

## Examples

| File | Topic |
|---|---|
| [`church.lam`](examples/church.lam) | numerals, `plus`, `mult` and `pow` from scratch |
| [`pred.lam`](examples/pred.lam) | Kleene's predecessor with pairs |
| [`loop.lam`](examples/loop.lam) | numerals as for-loops: factorial and Fibonacci without recursion |
| [`fix.lam`](examples/fix.lam) | Y, Turing's Θ and Z, and why Z needs call-by-value |
| [`ackermann.lam`](examples/ackermann.lam) | Ackermann with Y, and with no recursion at all |

Each file says what to run and suggests lines to try. The handout
[`handout.md`](handout.md) walks through the first three in class order, with
real traces; [`handout.html`](handout.html) is the same as a styled page to
open in a browser.

## Food for thought

- `(\x. y) ((\x. x x) (\x. x x))` is `y` after one step of normal order. What
  does `--cbv` do with it, and why?
- Under `--applicative`, `let Y = \f. (\x. f (x x)) (\x. f (x x)) in 0` never
  finishes, although it never uses `Y`. Why?
- Factorial of 4 takes 8122 steps with Y and 1029 with the loop of `loop.lam`.
  Where does normal order waste work?
- `(\x. x x) ((\y. y) z)` takes 3 steps under `--cbn` and 2 under `--cbv`.
  Where does the extra step come from?
- Write `even` with Y, then without any fixpoint combinator.
