/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Grid.SevenLabels
public import Lift30.Incidence.CapLine

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace Seven

open Complex BandGap.Lift

def ticks : Finset ℝ := (Icc (0:ℤ) 6).image (Int.cast (R:=ℝ))

theorem ticks_card : ticks.card = 7 := by
  rw [ticks,card_image_of_injective _ Int.cast_injective,Int.card_Icc]
  rfl

theorem coord {x : ℂ} (hx : x ∈ grid) : x.re ∈ ticks ∧ x.im ∈ ticks := by
  obtain ⟨i,hi,j,hj,rfl⟩ := mem_grid.mp hx
  exact ⟨mem_image_of_mem _ hi,mem_image_of_mem _ hj⟩

theorem bound : LineBound grid 7 := by
  intro X hX h
  obtain ⟨p,v,hv⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).mp h
  rw [← ticks_card]
  by_cases he : v.re = 0
  · refine card_le_card_of_injOn Complex.im (fun x hx => (coord (hX hx)).2) ?_
    intro x hx y hy hxy
    refine Complex.ext ?_ hxy
    obtain ⟨t,ht⟩ := hv x hx
    obtain ⟨u,hu⟩ := hv y hy
    change x = t • v + p at ht
    change y = u • v + p at hu
    rw [ht,hu,add_re,add_re,smul_re,smul_re,he,smul_zero,smul_zero]
  refine card_le_card_of_injOn Complex.re (fun x hx => (coord (hX hx)).1) ?_
  intro x hx y hy hxy
  obtain ⟨t,ht⟩ := hv x hx
  obtain ⟨u,hu⟩ := hv y hy
  change x = t • v + p at ht
  change y = u • v + p at hu
  rw [ht,hu,add_re,add_re,smul_re,smul_re,smul_eq_mul,smul_eq_mul] at hxy
  rw [ht,hu,mul_right_cancel₀ he (add_right_cancel hxy)]

theorem not_three : ¬LineBound grid 3 := by
  intro h
  let A := ticks.image (fun x => x • (1:ℂ))
  have hs : A ⊆ grid := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact mem_grid.mpr ⟨i,hi,0,by simp,by apply Complex.ext <;> simp [point]⟩
  have hc : A.card = 7 := by
    rw [show A = _ from rfl,card_image_of_injective _ (show Function.Injective
      (fun x : ℝ => x • (1:ℂ)) from ?_),ticks_card]
    intro x y he
    have := congrArg Complex.re he
    simpa using this
  have hl := h.by_diff hs (p:=0) (v:=1) (by
    intro z hz
    obtain ⟨x,_,rfl⟩ := mem_image.mp hz
    exact ⟨x,sub_zero _⟩)
  omega

theorem noncol : ¬Collinear ℝ (grid : Set ℂ) := by
  intro h
  have hh := bound grid (Subset.refl _) h
  rw [card] at hh
  omega

end Seven

end Directions.Critical
