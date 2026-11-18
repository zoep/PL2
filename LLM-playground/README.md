# LLM Playground

A space for experimenting in class with LLMs, formal verification and programming languages.

### 1. Merge sort ([`mergesort.v`](mergesort.v), 23/10/2026)

**Prompt:** Can you write an efficient sorting function on lists in Rocq and prove it correct? Do it in a new file.

**Model:** Claude Opus 5.5, effort max

**Result:** merge sort on `list nat`, with a proof (`msort_correct`) that the output is sorted and a permutation of the input. The proof uses no axioms.

### 2. Lambda calculus playground ([`lambda-calculus/`](lambda-calculus), 13/11/2026)

**Prompt:** Distil the Jebus interpreter so that it contains only what is necessary to use it as a playground for Church numerals, fixpoint combinators and the Church numeral examples (arithmetic, predecessor, numerals as loops, Ackermann).

**Model:** Claude Opus 5.5, effort max

**Result:** an untyped lambda calculus interpreter in one Haskell file ([`Lambda.hs`](lambda-calculus/Lambda.hs)) with numerals, pairs, a small prelude, and normal-order, applicative, call-by-name and call-by-value evaluation with step-by-step traces. Five examples: Church arithmetic, Kleene's predecessor, numerals as loops, fixpoint combinators (Y, Θ, Z) and Ackermann with and without recursion.
