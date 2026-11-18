# LLM Playground

A space for experimenting in class with LLMs, formal verification and programming languages.

### 1. Merge sort ([`mergesort/`](mergesort), 23/10/2026)

**Prompt:** Can you write an efficient sorting function on lists in Rocq and prove it correct? Do it in a new file.

**Model:** Claude Opus 5.5, effort max

**Result:** merge sort on `list nat`, with a proof (`msort_correct`) that the output is sorted and a permutation of the input. The proof uses no axioms.

### 2. Compiler from Imp to a stack machine ([`compiler/`](compiler), 30/10/2026)

**Prompt:** Write a compiler from Imp to a stack machine and prove it correct. Do it in a new file. Use the Imp from lectures/Rocq.

**Model:** Claude Opus 5.5, effort max

**Result:** a compiler from the Imp of the lectures to a stack machine with 11 instructions, compiling boolean expressions to jumps (with short-circuit `&&` and `||`), and a proof (`compile_correct`) that a program terminates in a state exactly when its compiled code does. A corollary covers divergence: a program has no final state exactly when its code has none. The proof uses no axioms.

### 3. Lambda calculus playground ([`lambda-calculus/`](lambda-calculus), 13/11/2026)

**Prompts** (in the [Jebus](https://github.com/zoep/jebus) repository, a lambda calculus interpreter from 2013):

1. How can I make this old project compile?
2. When the project is ready, give me 3 useful examples to show to my lambda calculus class about Church numerals.

Follow-ups: *What is a function that needs recursion to be expressed, where for loops are not enough?* (answer: Ackermann's function), and then *I want you to distil the interpreter in PL2 so that it contains only what is necessary so that it can be used as a playground for Church numerals, fixpoint combinators, and what you wrote in the report.*

**Model:** Claude Opus 5.5, effort max

**Result:** Jebus builds again with a modern GHC (a new cabal file and two one-line fixes) and has four new examples: Church arithmetic, the predecessor, numerals as loops, and Ackermann. The distilled interpreter is an untyped lambda calculus in one Haskell file ([`Lambda.hs`](lambda-calculus/Lambda.hs)) with numerals, pairs, a small prelude, and normal-order, applicative, call-by-name and call-by-value evaluation with step-by-step traces. Five examples: Church arithmetic, Kleene's predecessor, numerals as loops, fixpoint combinators (Y, Θ, Z) and Ackermann with and without recursion, plus a [handout](lambda-calculus/handout.md) for class.
