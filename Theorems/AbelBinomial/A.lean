import Mathlib

/-!
# Abel's binomial theorem: statement A (Noether)

Source (Wikipedia, "Abel's binomial theorem", citing MathWorld; N. H. Abel 1826):
  Σ_{k=0}^{m} C(m, k) (w + m − k)^{m−k−1} (z + k)^k = w⁻¹ (z + w + m)^m.
-/

namespace TuriMath.AbelBinomial.A

/-- Abel's binomial theorem.

Mapping from the source quote to the Lean:
* `m` (upper summation limit, a count of terms) ↦ `m : ℕ`.
* `w`, `z` (no domain given on the page) ↦ `w z : ℂ`, the widest classical reading.
* `w⁻¹` appears on the right ↦ hypothesis `w ≠ 0` (the only one).
* `Σ_{k=0}^{m}` ↦ `∑ k ∈ Finset.range (m + 1)`.
* `C(m, k)` ↦ `(m.choose k : ℂ)`.
* `(w + m − k)^{m−k−1}` ↦ `(w + m - k) ^ ((m : ℤ) - k - 1)`, an integer power (`zpow`), since the
  exponent is `−1` at `k = m`; for `k < m` it agrees with the natural power (with `0 ^ 0 = 1`).
* `(z + k)^k` ↦ `(z + k) ^ k`, natural power (`0 ^ 0 = 1` at `k = 0`).
* `w⁻¹ (z + w + m)^m` ↦ `w⁻¹ * (z + w + m) ^ m`.
-/
def Statement : Prop :=
  ∀ (m : ℕ) (w z : ℂ), w ≠ 0 →
    ∑ k ∈ Finset.range (m + 1),
        (m.choose k : ℂ) * (w + m - k) ^ ((m : ℤ) - k - 1) * (z + k) ^ k
      = w⁻¹ * (z + w + m) ^ m

/-! ## Sanity section

The only hypothesis is `w ≠ 0`; it can hold (with any `m`, `z`). -/
example : ∃ (_m : ℕ) (w _z : ℂ), w ≠ 0 := ⟨0, 1, 0, one_ne_zero⟩

/-- Check that the `zpow` encoding gives the source's terms at `m = 1`:
`k = 0` term is `(w + 1)^0 · z^0 = 1`, `k = 1` term is `w⁻¹ (z + 1)`. -/
example (w z : ℂ) :
    ∑ k ∈ Finset.range (1 + 1),
        ((1 : ℕ).choose k : ℂ) * (w + (1 : ℕ) - k) ^ (((1 : ℕ) : ℤ) - k - 1) * (z + k) ^ k
      = 1 + w⁻¹ * (z + 1) := by
  simp [Finset.sum_range_succ]

end TuriMath.AbelBinomial.A
