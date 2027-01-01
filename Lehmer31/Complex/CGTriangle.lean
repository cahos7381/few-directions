/-
Few Directions Project. Apache-2.0.
-/
module

public import Lehmer31.Complex.CGForward

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

/-! A three-point test. Its normalized maps are the identity,
unit translation and multiplication by q. -/

def apex (q : ℂ) : Point := (0,q⁻¹)
def triangle (q : ℂ) : Finset Point := {(0,1),(-1,1),apex q}

variable {q : ℂ} {p z : Point}

theorem nonzero (hq : 1<‖q‖) : q≠0 := norm_pos_iff.mp (zero_lt_one.trans hq)

theorem expanding (hq : 1<‖q‖) : Infinite q := by
  intro n hn he
  have h := one_lt_pow₀ hq hn.ne'
  rw [←norm_pow,he,norm_one] at h
  exact lt_irrefl _ h

theorem apex_height (hq : 1<‖q‖) : q⁻¹ ≠ 1 :=
  fun h => (expanding hq).ne_one (inv_eq_one.mp h)

theorem triangle_card (hq : 1<‖q‖) : (triangle q).card = 3 := by
  have h := (apex_height hq).symm
  simp [triangle,apex,h]

theorem triangle_active (hq : 1<‖q‖) : Admissible (triangle q) := by
  refine ⟨?_,⟨(0,1),by simp [triangle],apex q,by simp [triangle],?_⟩,
    ⟨(0,1),by simp [triangle],(-1,1),by simp [triangle],apex q,by simp [triangle],?_⟩⟩
  · intro z hz
    simp only [triangle,mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl <;> simp [apex,nonzero hq]
  · simpa [apex] using expanding hq
  · simp [determinant,apex,sub_ne_zero.mpr (apex_height hq).symm]

theorem slope_symm (p z : Point) : slope p z = slope z p := by
  unfold slope
  by_cases h : p.2=z.2
  · simp [h]
  rw [ite_eq_right h,ite_eq_right (Ne.symm h),←neg_sub p.1 z.1,←neg_sub z.2 p.2,neg_div_neg_eq]

theorem slope_cross (hq : 1<‖q‖) {A : Finset ℂ} (hz : z∈triangle q) (hp : p∈baseline A) :
    ∃ t ∈ A ∪ A.image (·+1) ∪ A.image (q*·), slope z p = some t := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
  simp only [triangle,mem_insert,mem_singleton] at hz
  rcases hz with rfl|rfl|rfl
  · exact ⟨x,mem_union_left _ (mem_union_left _ hx),by simp [slope]⟩
  · exact ⟨x+1,mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hx)),by simp [slope]⟩
  exact ⟨q*x,mem_union_right _ (mem_image_of_mem _ hx),by simp [slope,apex,nonzero hq,mul_comm]⟩

theorem slope_external (hp : p∈triangle q) (hz : z∈triangle q) :
    slope p z = none ∨ slope p z = some 0 ∨ slope p z = slope (-1,1) (apex q) := by
  simp only [triangle,mem_insert,mem_singleton] at hp hz
  rcases hp with rfl|rfl|rfl <;> rcases hz with rfl|rfl|rfl
  · simp [slope]
  · simp [slope]
  · unfold slope apex; dsimp only;split <;> simp
  · simp [slope]
  · simp [slope]
  · exact Or.inr (Or.inr rfl)
  · rw [slope_symm]; unfold slope apex; dsimp only;split <;> simp
  · exact Or.inr (Or.inr (slope_symm _ _))
  · simp [slope]

end ComplexGap

end Directions.Critical
