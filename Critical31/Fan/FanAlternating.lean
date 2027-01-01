/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Fan.FanScale

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ScaledFan

variable {P : Finset ℂ} (C : ScaledFan P) {i j : ℤ} {a b t : ℝ}

def T := max (C.t 0) (C.t 0)⁻¹
def front (i : ℤ) := max 1 (C.t i)⁻¹
def back (i : ℤ) := max 1 (C.t i)

theorem even_t (h : Even (j-i)) : C.t j = C.t i := by
  have hp : Function.Periodic C.t 2 := by
    intro k
    rw [show k+2=k+1+1 by omega,C.t_next,C.t_next,inv_inv]
  obtain ⟨r,hr⟩ := h
  have he : j = i+r • (2:ℤ) := by simp only [zsmul_eq_mul,Int.cast_id];omega
  rw [he,hp.zsmul r i]

theorem odd_t (h : Odd (j-i)) : C.t j = (C.t i)⁻¹ := by
  rw [← C.t_next]
  apply C.even_t
  rw [Int.even_iff]
  rw [Int.odd_iff] at h
  omega

theorem max_eq (i : ℤ) : max (C.t i) (C.t i)⁻¹ = C.T := by
  unfold T
  rcases Int.even_or_odd (i-0) with h|h
  · rw [C.even_t h]
  rw [C.odd_t h,inv_inv,max_comm]

theorem scale : 1 ≤ C.T := by
  by_cases h : 1 ≤ C.t 0
  · exact le_max_of_le_left h
  exact le_max_of_le_right ((one_le_inv₀ (C.tpos _)).mpr (le_of_not_ge h))

theorem odd (h : 1 < C.T) : Odd C.s := by
  by_contra! he
  have ht : Even ((0:ℤ)+C.s-0) := by
    obtain ⟨k,hk⟩ := he
    exact ⟨k,by omega⟩
  have hh := C.even_t ht
  rw [C.t_turn] at hh
  change 1 < max (C.t 0) (C.t 0)⁻¹ at h
  rw [hh,max_self] at h
  have ha := inv_lt_one_of_one_lt₀ h
  rw [hh] at ha
  exact ha.not_ge h.le

theorem orient (i : ℤ) :
    C.front i = 1 ∧ C.back i = C.T ∨ C.front i = C.T ∧ C.back i = 1 := by
  unfold front back
  rw [← C.max_eq i]
  rcases le_total 1 (C.t i) with h|h
  · have hb := (inv_le_one₀ (C.tpos _)).mpr h
    exact Or.inl ⟨max_eq_left hb,(max_eq_right h).trans (max_eq_left (hb.trans h)).symm⟩
  have hb := (one_le_inv₀ (C.tpos _)).mpr h
  exact Or.inr ⟨(max_eq_right hb).trans (max_eq_right (h.trans hb)).symm,max_eq_left h⟩

theorem front_pos (i : ℤ) : 0 < C.front i := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
theorem back_pos (i : ℤ) : 0 < C.back i := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
theorem front_mul (i : ℤ) : C.front i * C.m i = C.u i := by
  unfold front m t
  rw [inv_div]
  rcases le_total (C.u i) (C.v i) with h|h
  · rw [min_eq_left h,max_eq_left ((div_le_one (C.vpos _)).mpr h),one_mul]
  rw [min_eq_right h,max_eq_right ((one_le_div (C.vpos _)).mpr h),div_mul_cancel₀ _ (C.vpos _).ne']

theorem back_mul (i : ℤ) : C.back i * C.m i = C.v i := by
  unfold back m t
  rcases le_total (C.u i) (C.v i) with h|h
  · rw [min_eq_left h,max_eq_right ((one_le_div (C.upos _)).mpr h),div_mul_cancel₀ _ (C.upos _).ne']
  rw [min_eq_right h,max_eq_left ((div_le_one (C.upos _)).mpr h),one_mul]

theorem swap (h : Odd (j-i)) : C.front j = C.back i ∧ C.back j = C.front i := by
  unfold front back
  rw [C.odd_t h,inv_inv]
  exact ⟨rfl,rfl⟩
theorem same (h : Even (j-i)) : C.front j = C.front i ∧ C.back j = C.back i := by
  unfold front back
  rw [C.even_t h]
  exact ⟨rfl,rfl⟩

end ScaledFan

end Directions.Critical
