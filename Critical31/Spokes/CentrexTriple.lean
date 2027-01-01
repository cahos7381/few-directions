/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Spokes.CentrexThreeRatios

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace SpokeTriple

variable (Q : SpokeTriple)

theorem asymmetric_upper (ht : 1 < Q.T) (hr : 1 ≤ Q.r) :
    (Q.r = 1 ∧ Q.a = Q.T-1) ∨ (Q.r = Q.T ∧ Q.a = Q.T^2-1) := by
  have hd : code (Q.T • Q.x + (1:ℝ) • Q.z) ∈ Q.D := by
    rw [one_smul]
    exact Q.two_sums.2
  have h₁ : Q.a = Q.T * Q.r - 1 := by
    have hx : code ((1:ℝ) • Q.x + Q.T • Q.z) ∈ Q.D := by
      rw [one_smul]
      exact Q.two_sums.1
    have htr : 1 < Q.T * Q.r := ht.trans_le (le_mul_of_one_le_right Q.s0.le hr)
    have he := Q.sum_right_bound zero_lt_one hx htr
    rw [div_one] at he
    exact le_antisymm he Q.lower_right
  rcases lt_trichotomy Q.r Q.T with h|h|h
  · have he := Q.sum_left_bound zero_lt_one hd (by simpa only [one_mul] using h)
    rw [div_one] at he
    have e : Q.r = 1 := by
      by_contra hne
      have hh : 0 < (Q.T+1)*(Q.r-1) := mul_pos (by linarith) (by exact sub_pos.mpr (hr.lt_of_ne (Ne.symm hne)))
      linarith
    exact Or.inl ⟨e,by rw [h₁,e,mul_one]⟩
  · exact Or.inr ⟨h,by rw [h₁,h,sq]⟩
  · have he := Q.sum_right_bound Q.s0 hd (by simpa only [one_mul] using h)
    rw [one_mul] at he
    have hh : Q.r / Q.T < Q.r := div_lt_self Q.pr ht
    have hl : Q.r < Q.T * Q.r := lt_mul_of_one_lt_left Q.pr ht
    linarith

theorem asymmetric (ht : 1 < Q.T) :
    Q.r = Q.T⁻¹ ∧ Q.a = Q.T-Q.T⁻¹ ∨
    Q.r = 1 ∧ Q.a = Q.T-1 ∨ Q.r = Q.T ∧ Q.a = Q.T^2-1 := by
  rcases le_or_gt 1 Q.r with hr|hr
  · exact Or.inr (Q.asymmetric_upper ht hr)
  have ht' : 1 < Q.rev.r := one_lt_inv₀ Q.pr |>.mpr hr
  rcases Q.rev.asymmetric_upper ht ht'.le with ⟨h,_⟩|⟨h,k⟩
  · exact False.elim (ht'.ne' h)
  change Q.r⁻¹ = Q.T at h
  change Q.a/Q.r = Q.T^2-1 at k
  have he := (div_eq_iff Q.pr.ne').mp k
  have hr' : Q.r = Q.T⁻¹ := inv_eq_iff_eq_inv.mp h
  refine Or.inl ⟨hr',?_⟩
  rw [he,hr']
  have := Q.s0
  field_simp

theorem symmetric (ht : Q.T = 1) :
    Q.r = 1 ∨ Q.a = |Q.r-1| := by
  have hd : code ((1:ℝ) • Q.x + (1:ℝ) • Q.z) ∈ Q.D := by
    have h := Q.two_sums.1
    rwa [ht, ← one_smul ℝ Q.x] at h
  rcases lt_trichotomy Q.r 1 with hr|hr|hr
  · have hu := Q.sum_left_bound zero_lt_one hd (by simpa only [one_mul] using hr)
    have hl := Q.lower_left
    rw [ht] at hl
    rw [div_one] at hu
    exact Or.inr (by rw [abs_of_neg (sub_neg.mpr hr)]; linarith)
  · exact Or.inl hr
  · have hu := Q.sum_right_bound zero_lt_one hd (by simpa only [one_mul] using hr)
    have hl := Q.lower_right
    rw [ht,one_mul] at hl
    rw [one_mul,div_one] at hu
    exact Or.inr (by rw [abs_of_pos (sub_pos.mpr hr)]; linarith)

end SpokeTriple

namespace IndexedSpokes

theorem triple_asymm (C : IndexedSpokes) (hs : 3 ≤ C.s) (ht : 1 < C.T) (i : ℤ) :
    ∃ r a : ℝ, 0 < r ∧ 0 < a ∧ C.p (i+2) = (-r) • C.p i + a • (C.M (i+1) • C.p (i+1)) ∧
      (r = C.T⁻¹ ∧ a = C.T-C.T⁻¹ ∨ r=1 ∧ a=C.T-1 ∨ r=C.T ∧ a=C.T^2-1) := by
  let Q := C.triple hs i
  exact ⟨Q.r,Q.a,Q.pr,Q.pa,Q.eq,Q.asymmetric ht⟩

theorem triple_symm (C : IndexedSpokes) (hs : 3 ≤ C.s) (ht : C.T = 1) (i : ℤ) :
    ∃ r a : ℝ, 0 < r ∧ 0 < a ∧ C.p (i+2) = (-r) • C.p i + a • (C.M (i+1) • C.p (i+1)) ∧
      (r = 1 ∨ a = |r-1|) := by
  let Q := C.triple hs i
  exact ⟨Q.r,Q.a,Q.pr,Q.pa,Q.eq,Q.symmetric ht⟩

end IndexedSpokes

end Directions.Critical
