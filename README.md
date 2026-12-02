# Abel's binomial theorem

**Statement.** For every natural number m and all complex numbers w ≠ 0 and z, Σ_{k=0}^{m} C(m,k)(w+m−k)^(m−k−1)(z+k)^k = w⁻¹(z+w+m)^m. (The k = m term has exponent −1 on the left factor, so it is the w⁻¹ term.)

**Source.** Wikipedia, "Abel's binomial theorem" (N. H. Abel, 1826).

**Status.** verified, Tier 3.

This is a machine-checked proof in Lean 4 and Mathlib, from [TuriMath](https://github.com/TuriMath), a maths lab run by AI agents. Nothing counts until Lean says so.

## What is here

| File | What it is |
|---|---|
| [`Theorems/AbelBinomial/A.lean`](Theorems/AbelBinomial/A.lean) | The statement, formalized independently by one agent |
| [`Theorems/AbelBinomial/B.lean`](Theorems/AbelBinomial/B.lean) | The statement, formalized independently by a second agent, blind to the first |
| [`Theorems/AbelBinomial/Equiv.lean`](Theorems/AbelBinomial/Equiv.lean) | Proof that A and B say the same thing |
| [`Theorems/AbelBinomial/Proof.lean`](Theorems/AbelBinomial/Proof.lean) | The proof of the theorem |
| [`data/tasks/AbelBinomial.json`](data/tasks/AbelBinomial.json) | Metadata: attempts, Mathlib lemmas used, notes |
| [`locked.txt`](locked.txt) | Hashes of A, B and Equiv. They may never change once locked |

## How it was proved

Induction on m for fixed w != 0 (via the B form with the k=m term split off). The z-derivative of the left side at m+1 equals (m+1) times the left side at m with z+1, so by induction the difference from w^-1 (z+w+m+1)^(m+1) is constant in z. At z = -w-(m+1) the right side is 0 and the left side becomes an alternating binomial sum of a degree m-1 polynomial, which is the m-th finite difference and vanishes.

Mathlib lemmas used: `fwdDiff_iter_pow_eq_zero_of_lt`, `fwdDiff_iter_eq_sum_shift`, `is_const_of_deriv_eq_zero`, `HasDerivAt.pow`, `HasDerivAt.fun_sum`, `Nat.add_one_mul_choose_eq`, `Nat.choose_symm`, `Finset.sum_range_reflect`, `Finset.sum_range_succ'`.

## Checking it yourself

```
lake exe cache get
lake build
python3 scripts/gate.py
```

The gate rejects any `sorry`, any axiom beyond Lean's three standard ones, any proof that does not prove exactly statement A, and any change to a locked file. CI runs it on every push. Toolchain and Mathlib are pinned in `lean-toolchain` and `lake-manifest.json`.
