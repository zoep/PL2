# Church Numerals

Three short programs to show in class, in this order. Each one is a file in
[`examples/`](examples), and every output below came from running it through
the `lambda` interpreter. [`handout.html`](handout.html) is the same handout as
a styled page.

```text
n  =  \f x. f (f ( ... (f x) ... ))     -- apply f to x, n times

0  =  \f x. x
1  =  \f x. f x
2  =  \f x. f (f x)
3  =  \f x. f (f (f x))
```

Install the `lambda` command once with `cabal install` in this directory, then
run an example with `lambda examples/church.lam`. Add `--trace` to print every
beta reduction, and `--applicative`, `--cbn` or `--cbv` to switch from normal
order to applicative order, call-by-name or call-by-value. Without installing,
write `cabal run -v0 lambda --` in place of `lambda`.

The calculus is untyped. A literal such as `3` is notation for the term
`\f x. f (f (f x))`, so it can be used directly as a function, and `(a, b)` is
notation for the pair `\s. s a b`. Every program can use a small prelude:
`true`, `false`, `not`, `fst`, `snd`, `succ`, `pred`, `iszero`, `plus`, `mult`
and `sub`. After the result, `lambda` prints how to read it as a number,
boolean or pair, and how many reductions it took.

## 1. Arithmetic from scratch

File: [`examples/church.lam`](examples/church.lam)

A numeral is the function that applies `f` a fixed number of times. Addition,
multiplication and exponentiation only rearrange those applications. This file
defines its own `plus` and `mult`, so nothing comes from the prelude.

| Definition | Meaning |
|---|---|
| `plus = \m n f x. m f (n f x)` | Apply `f` n times, then m more times. |
| `mult = \m n f. m (n f)` | Do "apply `f` n times", m times. This is function composition. |
| `pow = \m n. n m` | Exponentiation is application, reversed: m turns `f` into f<sup>m</sup>, and n does that n times. |

```text
let two   = \f x. f (f x) in
let three = \f x. f (f (f x)) in

let plus = \m n f x. m f (n f x) in
let mult = \m n f. m (n f) in
let pow  = \m n. n m in

plus two three
```

```text
$ lambda --trace examples/church.lam
(\two . (\three . (\plus . (\mult . (\pow . plus two three) (\m . \n . n m)) (\m . \n . \f . m (n f))) (\m . \n . \f . \x . m f (n f x))) (\f . \x . f (f (f x)))) (\f . \x . f (f x)) =>
(\three . (\plus . (\mult . (\pow . plus (\f . \x . f (f x)) three) (\m . \n . n m)) (\m . \n . \f . m (n f))) (\m . \n . \f . \x . m f (n f x))) (\f . \x . f (f (f x))) =>
(\plus . (\mult . (\pow . plus (\f . \x . f (f x)) (\f . \x . f (f (f x)))) (\m . \n . n m)) (\m . \n . \f . m (n f))) (\m . \n . \f . \x . m f (n f x)) =>
(\mult . (\pow . (\m . \n . \f . \x . m f (n f x)) (\f . \x . f (f x)) (\f . \x . f (f (f x)))) (\m . \n . n m)) (\m . \n . \f . m (n f)) =>
(\pow . (\m . \n . \f . \x . m f (n f x)) (\f . \x . f (f x)) (\f . \x . f (f (f x)))) (\m . \n . n m) =>
(\m . \n . \f . \x . m f (n f x)) (\f . \x . f (f x)) (\f . \x . f (f (f x))) =>
(\n . \f . \x . (\f . \x . f (f x)) f (n f x)) (\f . \x . f (f (f x))) =>
\f . \x . (\f . \x . f (f x)) f ((\f . \x . f (f (f x))) f x) =>
\f . \x . (\x . f (f x)) ((\f . \x . f (f (f x))) f x) =>
\f . \x . f (f ((\f . \x . f (f (f x))) f x)) =>
\f . \x . f (f ((\x . f (f (f x))) x)) =>
\f . \x . f (f (f (f (f x))))
-- = 5
-- 11 beta reductions
```

Each `=>` is one reduction. The first five substitute the five `let`
definitions, since a `let` is an application in disguise. The last six are the
addition: `m := two`, `n := three`, then `two` and `three` each apply `f`. The
interpreter prints `\m n f x.` in full, as `\m . \n . \f . \x .`

**Try replacing the last line with:**

- `mult two three` gives `\f . \x . f (f (f (f (f (f x)))))`, which is 6.
- `pow two three` gives `\x . \x' . x (x (x (x (x (x (x (x x')))))))`, which
  is 8. The inner `x` was renamed `x'` to avoid variable capture. Run it with
  `--trace` to watch the renaming happen.
- `three not true` gives `\x . \y . y`, which is `false`: `not` applied three
  times. A numeral is a loop. `lambda` reads the result as `0 (= false)`,
  because 0 and `false` are the same term.
- `plus 2 3 f x` gives `f (f (f (f (f x))))`. Applied to the free variables
  `f` and `x`, a numeral shows its iteration directly.
- `(\n. pow n n) 3` gives `-- = 27`: 3<sup>3</sup>, by the self-application
  `n n`. A Hindley–Milner type checker rejects this term but accepts `pow 3 3`.
  Why?

## 2. Predecessor: Kleene's pair trick

File: [`examples/pred.lam`](examples/pred.lam)

Going up is easy: `succ` adds one more `f`. Going down is hard, because a
numeral can only apply `f` more times, never fewer. The trick is to count up
from 0 with a pair that remembers the previous value, sliding it forward n
times.

```text
(0, 0) → (1, 0) → (2, 1) → (3, 2) → (4, 3) → snd → 3
```

```text
let shift  = \p. (succ (fst p), fst p) in       -- (i, _) -> (i+1, i)
let mypred = \n. snd (n shift (0, 0)) in

mypred 4
```

This is also how the prelude defines `pred`.

```text
$ lambda --applicative --trace examples/pred.lam | tail -6
(\s . s (\f . \x . f (f (f (f x)))) (\f . \x . f (f (f x)))) (\x . \y . y) =>
(\x . \y . y) (\f . \x . f (f (f (f x)))) (\f . \x . f (f (f x))) =>
(\y . y) (\f . \x . f (f (f x))) =>
\f . \x . f (f (f x))
-- = 3
-- 48 beta reductions
```

The first line is the pair (4, 3), encoded as `\s . s 4 3`, applied to the
selector for its second component, `\x . \y . y`. Three reductions later only 3
is left. Normal order gets the same answer in 38 reductions.

**Try replacing the last line with:**

- `4 shift (0, 0)` gives
  `\s . s (\f . \x . f (f (f (f x)))) (\f . \x . f (f (f x)))`, the pair (4, 3)
  itself, before `snd` takes it apart. `lambda` reads it as `(4, 3)`.
- `mypred 0` gives `\f . \x . x`, which is 0, not −1: Church numerals are
  natural numbers.
- `sub 2 5` gives `\f . \x . x`, which is 0. The prelude's `sub m n` is
  `n pred m`, so subtraction truncates at zero.

**Cost.** `pred` climbs all the way up from 0, so it takes O(n) reductions:
`mypred 4` takes 38 and `mypred 8` takes 70. `sub m n` applies `pred` n times,
so it takes O(m·n).

## 3. Numerals are for-loops

File: [`examples/loop.lam`](examples/loop.lam)

`n body start` runs `body` n times from `start`, so a numeral is a bounded loop.
With the loop state kept in a pair (i, i!), factorial needs no recursion at all.

```text
(0, 1) → (1, 1) → (2, 2) → (3, 6) → (4, 24) → snd → 24
```

```text
let step = \p. (succ (fst p), mult (succ (fst p)) (snd p)) in       -- (i, i!) -> (i+1, (i+1)!)
let fact = \n. snd (n step (0, 1)) in

let fib = \n. fst (n (\p. (snd p, plus (fst p) (snd p))) (0, 1)) in   -- (a, b) -> (b, a+b)

fact 4
```

```text
$ lambda examples/loop.lam
\f . \x . f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f x)))))))))))))))))))))))
-- = 24
-- 1029 beta reductions
```

Twenty-four applications of `f`: the numeral 24.

| Factorial of 4 | Normal order | Applicative order | Call-by-name | Call-by-value |
|---|---|---|---|---|
| Recursion with Y: `Y F 4` | 24 in 8,122 reductions | never terminates | f<sup>24</sup> x in 8,124 reductions | never terminates |
| Recursion with Z: `Z G 4` | 24 in 8,251 reductions | never terminates | f<sup>24</sup> x in 8,253 reductions | f<sup>24</sup> x in 564 reductions |
| This loop: `fact 4` | 24 in 1,029 reductions | 24 in 110 reductions | f<sup>24</sup> x in 1,031 reductions | f<sup>24</sup> x in 856 reductions |

`Y F 4` and `Z G 4` are from [`fix.lam`](examples/fix.lam). Call-by-name and
call-by-value stop at the first λ, so their columns apply each term to the free
variables `f` and `x`. Neither Y nor Z has a normal form, and applicative order
normalizes them before using them, so it never stops. Call-by-name passes
arguments unevaluated, as normal order does, so every fixpoint combinator
works, at normal order's cost plus the two reductions for `f` and `x`.
Call-by-value evaluates arguments first: Z hides its self-application behind
`\v`, so it works, while the self-application `x x` in Y is evaluated forever.
Z also needs `G`, which delays the branches of the if. The loop needs no
fixpoint and finishes under every strategy. This is the line between primitive
recursion and general recursion. Food for thought: why is applicative order
almost ten times faster on the loop?

**Try replacing the last line with:**

- `fib 6` gives `\f . \x . f (f (f (f (f (f (f (f x)))))))`, which is 8. The
  state is two consecutive Fibonacci numbers, stepped as (a, b) → (b, a+b).
- `fact 4 f x` gives
  `f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f x)))))))))))))))))))))))`.
  Run it with `--cbn` or `--cbv`. Neither reduces under a lambda, so `fact 4`
  alone stops at a value that still contains redexes. Applied to the free
  variables `f` and `x`, it has to finish.

---

Two more examples continue from here: [`fix.lam`](examples/fix.lam) has the
fixpoint combinators Y, Turing's Θ and Z, and shows why Z needs call-by-value;
[`ackermann.lam`](examples/ackermann.lam) computes Ackermann's function with Y
and with no recursion at all.

All outputs were produced by `lambda`. When a bound variable would capture a
free one, the interpreter renames it with a prime, as in `x'`; the terms are
alpha-equivalent.
