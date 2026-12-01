import Theorems.AbelBinomial.A
import Theorems.AbelBinomial.B
import Theorems.AbelBinomial.Equiv

namespace TuriMath.AbelBinomial

open Finset

/-- Statement-B form of the left-hand side, for fixed `w`, as a function of `z`. -/
noncomputable def S (w : ℂ) (m : ℕ) (z : ℂ) : ℂ :=
  (∑ k ∈ range m, (m.choose k : ℂ) * (w + ((m - k : ℕ) : ℂ)) ^ (m - k - 1) * (z + (k : ℂ)) ^ k)
    + w⁻¹ * (z + (m : ℂ)) ^ m

lemma hasDerivAt_S (w : ℂ) (m : ℕ) (z : ℂ) :
    HasDerivAt (S w (m + 1)) (((m + 1 : ℕ) : ℂ) * S w m (z + 1)) z := by
  have hterm : ∀ k : ℕ, HasDerivAt
      (fun z : ℂ => ((m + 1).choose k : ℂ) * (w + ((m + 1 - k : ℕ) : ℂ)) ^ (m + 1 - k - 1) *
        (z + (k : ℂ)) ^ k)
      (((m + 1).choose k : ℂ) * (w + ((m + 1 - k : ℕ) : ℂ)) ^ (m + 1 - k - 1) *
        ((k : ℂ) * (z + (k : ℂ)) ^ (k - 1))) z := by
    intro k
    have := (((hasDerivAt_id z).add_const (k : ℂ)).pow k).const_mul
      (((m + 1).choose k : ℂ) * (w + ((m + 1 - k : ℕ) : ℂ)) ^ (m + 1 - k - 1))
    simpa [mul_assoc] using this
  have hsum := HasDerivAt.fun_sum (u := range (m + 1)) (fun k _ => hterm k)
  have hlast : HasDerivAt (fun z : ℂ => w⁻¹ * (z + ((m + 1 : ℕ) : ℂ)) ^ (m + 1))
      (w⁻¹ * (((m + 1 : ℕ) : ℂ) * (z + ((m + 1 : ℕ) : ℂ)) ^ m)) z := by
    have := (((hasDerivAt_id z).add_const ((m + 1 : ℕ) : ℂ)).pow (m + 1)).const_mul w⁻¹
    simpa using this
  have h := hsum.add hlast
  convert h using 1
  · ext z; simp [S]
  · rw [sum_range_succ' _ m]
    simp only [S]
    have e : ∀ j ∈ range m,
        ((m + 1).choose (j + 1) : ℂ) * (w + ((m + 1 - (j + 1) : ℕ) : ℂ)) ^ (m + 1 - (j + 1) - 1) *
          (((j + 1 : ℕ) : ℂ) * (z + ((j + 1 : ℕ) : ℂ)) ^ (j + 1 - 1))
        = ((m + 1 : ℕ) : ℂ) * ((m.choose j : ℂ) * (w + ((m - j : ℕ) : ℂ)) ^ (m - j - 1) *
            (z + 1 + (j : ℂ)) ^ j) := by
      intro j _
      have hc : ((m + 1).choose (j + 1) : ℂ) * ((j + 1 : ℕ) : ℂ)
          = ((m + 1 : ℕ) : ℂ) * (m.choose j : ℂ) := by
        exact_mod_cast (Nat.add_one_mul_choose_eq m j).symm
      have hz : (z + ((j + 1 : ℕ) : ℂ)) = z + 1 + (j : ℂ) := by push_cast; ring
      rw [Nat.add_sub_add_right, hz]
      simp only [Nat.add_sub_cancel]
      linear_combination
        ((w + ((m - j : ℕ) : ℂ)) ^ (m - j - 1) * (z + 1 + (j : ℂ)) ^ j) * hc
    rw [sum_congr rfl e, ← mul_sum]
    simp
    ring

/-- The `m`-th finite difference of a polynomial of degree `m - 1` vanishes. -/
lemma alt_sum_zero (m : ℕ) (hm : 1 ≤ m) (w : ℂ) :
    ∑ k ∈ range (m + 1), (-1 : ℂ) ^ k * (m.choose k : ℂ) * (w + ((m - k : ℕ) : ℂ)) ^ (m - 1) = 0 := by
  have h := congrFun (fwdDiff_iter_pow_eq_zero_of_lt (R := ℂ) (j := m - 1) (n := m) (by omega)) w
  rw [fwdDiff_iter_eq_sum_shift] at h
  simp only [Pi.zero_apply] at h
  have h2 : ∑ k ∈ range (m + 1), (-1 : ℂ) ^ (m - k) * (m.choose k : ℂ) * (w + (k : ℂ)) ^ (m - 1) = 0 := by
    rw [← h]
    refine sum_congr rfl fun k _ => ?_
    simp [zsmul_eq_mul]
  rw [← sum_range_reflect] at h2
  rw [← h2]
  refine sum_congr rfl fun k hk => ?_
  have hk := Finset.mem_range.1 hk
  have e1 : m + 1 - 1 - k = m - k := by omega
  have e2 : m - (m - k) = k := by omega
  rw [e1, e2, Nat.choose_symm (by omega)]

lemma S_at_zero (w : ℂ) (hw : w ≠ 0) (m : ℕ) (hm : 1 ≤ m) : S w m (-w - (m : ℂ)) = 0 := by
  have h := alt_sum_zero m hm w
  rw [sum_range_succ] at h
  rw [S, ← h]
  have hlast : w⁻¹ * (-w - (m : ℂ) + (m : ℂ)) ^ m
      = (-1 : ℂ) ^ m * (m.choose m : ℂ) * (w + ((m - m : ℕ) : ℂ)) ^ (m - 1) := by
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    simp only [Nat.choose_self, Nat.cast_one, Nat.sub_self, Nat.cast_zero, add_zero,
      Nat.add_sub_cancel, mul_one]
    field_simp
    ring
  rw [hlast]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  have hk := Finset.mem_range.1 hk
  have hz : (-w - (m : ℂ) + (k : ℂ)) = -(w + ((m - k : ℕ) : ℂ)) := by
    rw [Nat.cast_sub hk.le]; ring
  have hp : (w + ((m - k : ℕ) : ℂ)) ^ (m - 1)
      = (w + ((m - k : ℕ) : ℂ)) ^ (m - k - 1) * (w + ((m - k : ℕ) : ℂ)) ^ k := by
    rw [← pow_add]; congr 1; omega
  rw [hz, neg_pow, hp]
  ring

theorem main : A.Statement := by
  intro m w z hw
  rw [lhs_eq]
  show S w m z = _
  induction m generalizing z with
  | zero => simp [S]
  | succ m ih =>
    have hd : ∀ z, HasDerivAt
        (fun z => S w (m + 1) z - w⁻¹ * (z + (w + ((m + 1 : ℕ) : ℂ))) ^ (m + 1)) 0 z := by
      intro z
      have h1 := hasDerivAt_S w m z
      have h2 : HasDerivAt (fun z : ℂ => w⁻¹ * (z + (w + ((m + 1 : ℕ) : ℂ))) ^ (m + 1))
          (w⁻¹ * (((m + 1 : ℕ) : ℂ) * (z + (w + ((m + 1 : ℕ) : ℂ))) ^ m)) z := by
        have := (((hasDerivAt_id z).add_const (w + ((m + 1 : ℕ) : ℂ))).pow (m + 1)).const_mul w⁻¹
        simpa using this
      refine (h1.sub h2).congr_deriv ?_
      rw [ih (z + 1)]
      push_cast
      have : z + 1 + w + (m : ℂ) = z + (w + ((m : ℂ) + 1)) := by ring
      rw [this]
      ring
    have hc := is_const_of_deriv_eq_zero
      (f := fun z => S w (m + 1) z - w⁻¹ * (z + (w + ((m + 1 : ℕ) : ℂ))) ^ (m + 1))
      (fun z => (hd z).differentiableAt) (fun z => (hd z).deriv) z (-w - ((m + 1 : ℕ) : ℂ))
    simp only [S_at_zero w hw (m + 1) (by omega)] at hc
    have : (-w - ((m + 1 : ℕ) : ℂ)) + (w + ((m + 1 : ℕ) : ℂ)) = 0 := by ring
    rw [this] at hc
    simp at hc
    have e : z + w + ((m + 1 : ℕ) : ℂ) = z + (w + ((m + 1 : ℕ) : ℂ)) := by ring
    rw [e]
    push_cast at hc ⊢
    linear_combination hc
