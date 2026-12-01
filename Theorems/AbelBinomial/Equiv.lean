import Theorems.AbelBinomial.A
import Theorems.AbelBinomial.B

namespace TuriMath.AbelBinomial

/-- The left-hand sides of A and B agree termwise (the `k = m` term is split off). -/
theorem lhs_eq (m : ℕ) (w z : ℂ) :
    ∑ k ∈ Finset.range (m + 1),
        (m.choose k : ℂ) * (w + m - k) ^ ((m : ℤ) - k - 1) * (z + k) ^ k
      = (∑ k ∈ Finset.range m,
        (m.choose k : ℂ) * (w + ((m - k : ℕ) : ℂ)) ^ (m - k - 1) * (z + (k : ℂ)) ^ k)
      + w⁻¹ * (z + (m : ℂ)) ^ m := by
  rw [Finset.sum_range_succ]
  congr 1
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hk := Finset.mem_range.1 hk
    have h1 : ((m : ℤ) - k - 1) = ((m - k - 1 : ℕ) : ℤ) := by omega
    have h2 : (w + m - k) = (w + ((m - k : ℕ) : ℂ)) := by
      rw [Nat.cast_sub hk.le]; ring
    rw [h1, zpow_natCast, h2]
  · simp

theorem equiv : A.Statement ↔ B.Statement := by
  constructor
  · intro h m w z hw
    rw [← lhs_eq]; exact h m w z hw
  · intro h m w z hw
    rw [lhs_eq]; exact h m w z hw

end TuriMath.AbelBinomial
