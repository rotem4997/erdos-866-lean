# Erdős Problem 866, case k = 3, in Lean 4

A machine-checked proof that **g₃(N) = 2 for N > 4**. This is Theorem 1 of Choi, Erdős and
Szemerédi (1975), together with its sharpness example.

## The statement

Pick a set A of numbers from {1, …, 2N}. Call A *good* if it contains the three sums
b₁ + b₂, b₁ + b₃ and b₂ + b₃ of some distinct positive integers b₁, b₂, b₃.

- If A has at least **N + 2** elements and N > 4, then A is good.
- The odd numbers together with 2 form a set of **N + 1** elements that is not good.

So the threshold g₃(N) is exactly 2. Erdős Problem
[#866](https://www.erdosproblems.com/866) asks for this threshold for k numbers b₁, …, b_k. It is
known for k ≤ 6 and open for larger k.

## The proof

- Three elements x < y < z of A work exactly when x + y + z is even and z < x + y. Then
  b = ((x+y−z)/2, (x+z−y)/2, (y+z−x)/2).
- **Upper bound**, by induction on N, following the 1975 paper:
  - If 2N−1 and 2N are not both in A, drop them and use the case N−1.
  - Otherwise any odd x with 3 ≤ x ≤ 2N−3 in A completes the triple (x, 2N−1, 2N).
  - If there is no such x, then A contains every even number, so (4, 6, 8) works.
  - The base case N = 5 is checked by `decide`.
- **Lower bound**: every sum b_i + b_j would have to be 2 or odd. Three odd sums are impossible
  by parity, and a sum of 2 is impossible because the b_i are distinct and positive.

## Prior work

Wouter van Doorn had already formalized this result, for N ≥ 4, as `h3` in his Lean file for
Erdős Problem 866 ([pinned copy](https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos866b.lean#L633)),
together with several new bounds. This repository is an independent, shorter proof that follows
the original 1975 argument.

## Lean

The main theorem is `Erdos866.erdos_866_three` in [`Erdos866Lean/Three.lean`](Erdos866Lean/Three.lean).
It depends only on the standard axioms `propext`, `Classical.choice` and `Quot.sound`.

The definitions `Erdos866.HasPairwiseSums` and `Erdos866.g` come from the formal statement of
Erdős Problem 866 in DeepMind's
[formal-conjectures](https://github.com/google-deepmind/formal-conjectures) repository
([PR #8418](https://github.com/google-deepmind/formal-conjectures/pull/8418)).

## Build

```bash
lake exe cache get
lake build
```

## Reference

S. L. G. Choi, P. Erdős and E. Szemerédi, *Some additive and multiplicative problems in number
theory*, Acta Arith. 27 (1975), 37–50.
