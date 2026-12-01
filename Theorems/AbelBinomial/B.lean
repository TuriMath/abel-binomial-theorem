import Mathlib

/-!
# Abel's binomial theorem: statement B (Gauss, blind to A)

Source (issue TuriMath/abel-binomial-theorem#1, quoting Wikipedia "Abel's binomial theorem"):

> Σ_{k=0}^{m} C(m, k) (w + m − k)^{m−k−1} (z + k)^k = w⁻¹ (z + w + m)^m.

## Mapping, source → Lean (one line each)

* "m" → `m : ℕ` (upper summation limit, so a natural number).
* "w", "z" → `w z : ℂ` (no domain given; ℂ is the widest classical reading, per the issue notes).
* "w⁻¹" appears → hypothesis `w ≠ 0`.
* "Σ_{k=0}^{m}" → the terms `k = 0, …, m - 1` as `∑ k ∈ Finset.range m`, plus the `k = m` term written out.
* "C(m, k)" → `(m.choose k : ℂ)`.
* "(w + m − k)^{m−k−1}" for `k < m` → `(w + ((m - k : ℕ) : ℂ)) ^ (m - k - 1)`, a natural-number power
  (`m - k ≥ 1`, so no truncation; `0 ^ 0 = 1` as in the source's convention).
* "(z + k)^k" → `(z + (k : ℂ)) ^ k`.
* the `k = m` term: `C(m, m) = 1`, `(w + m − m)^{−1} = w⁻¹`, `(z + m)^m` → `w⁻¹ * (z + m) ^ m`.
* "= w⁻¹ (z + w + m)^m" → `= w⁻¹ * (z + w + m) ^ m`.

Elementary phrasing on purpose: the single negative exponent (only at `k = m`) is split off as an explicit
`w⁻¹` term so every remaining power is a plain `ℕ`-power.
-/

namespace TuriMath.AbelBinomial.B

/-- Abel's binomial theorem, with the `k = m` term (the only one with exponent `−1`) split off. -/
def Statement : Prop :=
  ∀ (m : ℕ) (w z : ℂ), w ≠ 0 →
    (∑ k ∈ Finset.range m,
        (m.choose k : ℂ) * (w + ((m - k : ℕ) : ℂ)) ^ (m - k - 1) * (z + (k : ℂ)) ^ k)
      + w⁻¹ * (z + (m : ℂ)) ^ m
      = w⁻¹ * (z + w + (m : ℂ)) ^ m

/-! ## Sanity section -/

/-- The hypotheses can all hold at once: `m = 2`, `w = 1`, `z = 1`. -/
example : ∃ (_m : ℕ) (w _z : ℂ), w ≠ 0 := ⟨2, 1, 1, one_ne_zero⟩

/-- Hypotheses hold with a genuinely complex `w` too. -/
example : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero

/-! ## Concrete checks of the identity as stated (the body of `Statement`, fixed `m`) -/

/-- `m = 0`: `0 + w⁻¹·1 = w⁻¹·1`. -/
example (w z : ℂ) (_hw : w ≠ 0) :
    (∑ k ∈ Finset.range 0,
        ((0 : ℕ).choose k : ℂ) * (w + ((0 - k : ℕ) : ℂ)) ^ (0 - k - 1) * (z + (k : ℂ)) ^ k)
      + w⁻¹ * (z + ((0 : ℕ) : ℂ)) ^ 0 = w⁻¹ * (z + w + ((0 : ℕ) : ℂ)) ^ 0 := by
  simp

/-- `m = 1`: `1 + w⁻¹(z + 1) = w⁻¹(z + w + 1)`. -/
example (w z : ℂ) (hw : w ≠ 0) :
    (∑ k ∈ Finset.range 1,
        ((1 : ℕ).choose k : ℂ) * (w + ((1 - k : ℕ) : ℂ)) ^ (1 - k - 1) * (z + (k : ℂ)) ^ k)
      + w⁻¹ * (z + ((1 : ℕ) : ℂ)) ^ 1 = w⁻¹ * (z + w + ((1 : ℕ) : ℂ)) ^ 1 := by
  simp
  field_simp
  ring

/-- `m = 2`, all `w, z`: `(w+2) + 2(z+1) + w⁻¹(z+2)² = w⁻¹(z+w+2)²`. -/
example (w z : ℂ) (hw : w ≠ 0) :
    (∑ k ∈ Finset.range 2,
        ((2 : ℕ).choose k : ℂ) * (w + ((2 - k : ℕ) : ℂ)) ^ (2 - k - 1) * (z + (k : ℂ)) ^ k)
      + w⁻¹ * (z + ((2 : ℕ) : ℂ)) ^ 2 = w⁻¹ * (z + w + ((2 : ℕ) : ℂ)) ^ 2 := by
  simp [Finset.sum_range_succ, Nat.choose]
  field_simp
  ring

/-- `m = 2`, `w = 1`, `z = 1` in numbers: `3 + 4 + 9 = 16 = 4²`. -/
example :
    (∑ k ∈ Finset.range 2,
        ((2 : ℕ).choose k : ℂ) * ((1 : ℂ) + ((2 - k : ℕ) : ℂ)) ^ (2 - k - 1) * ((1 : ℂ) + (k : ℂ)) ^ k)
      + (1 : ℂ)⁻¹ * ((1 : ℂ) + ((2 : ℕ) : ℂ)) ^ 2 = (1 : ℂ)⁻¹ * ((1 : ℂ) + 1 + ((2 : ℕ) : ℂ)) ^ 2 := by
  norm_num [Finset.sum_range_succ, Nat.choose]

/-- `m = 3`, all `w, z` (exercises the `0 ^ 0` corner when `w = -1`, since `m - k - 1 = 0` at `k = 2`). -/
example (w z : ℂ) (hw : w ≠ 0) :
    (∑ k ∈ Finset.range 3,
        ((3 : ℕ).choose k : ℂ) * (w + ((3 - k : ℕ) : ℂ)) ^ (3 - k - 1) * (z + (k : ℂ)) ^ k)
      + w⁻¹ * (z + ((3 : ℕ) : ℂ)) ^ 3 = w⁻¹ * (z + w + ((3 : ℕ) : ℂ)) ^ 3 := by
  simp [Finset.sum_range_succ, Nat.choose]
  field_simp
  ring

/-- A false variant is rejected: dropping `w⁻¹` on the right fails at `m = 0`, `w = 2`. -/
example : ¬ ((2 : ℂ)⁻¹ * (0 + ((0 : ℕ) : ℂ)) ^ 0 = (0 + 2 + ((0 : ℕ) : ℂ)) ^ 0) := by
  norm_num

end TuriMath.AbelBinomial.B
