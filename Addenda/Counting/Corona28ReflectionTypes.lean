module

public import Addenda.Counting.Corona28ReflectionCount

/-!
# Exact reflection types of the two large runner-up families
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate Pointwise Classical

namespace Directions.Corona

open Phase Turn Turn.Petals Turn.Shapes Turn.Rim Bands Bands.Critical

variable {P Q U V X Y C D T S A B : Finset ℂ} {h q k r n m e : ℕ} {a b c d g v z x y : ℂ}


theorem Reflected.rotate (w : Reflected T) (ha : a≠0) : Reflected (shift a T) := by
  obtain ⟨d,hd,hf⟩ := w
  refine ⟨a*(a*d),mul_ne_zero ha (mul_ne_zero ha hd),?_⟩
  conv_rhs => rw [←hf]
  rw [Bands.flip,Bands.flip,shift,shift,image_image,image_image]
  apply image_congr
  intro x _
  rw [Function.comp_apply,Function.comp_apply,mul_div_mul_left _ _ ha,mul_div_assoc]

theorem reflected_rotated (ha : a≠0) : Reflected (shift a T) ↔ Reflected T := by
  refine ⟨fun w => ?_,fun w => w.rotate ha⟩
  simpa only [shift_comp,inv_mul_cancel₀ ha,shift_one] using w.rotate (inv_ne_zero ha)

theorem triple_asymmetric (he : 0<e) (hv : ‖v‖=1) (hd : Distinct v 4) :
    ¬Reflected (triple e v) := by
  rintro ⟨a,ha,hf⟩
  have hp : 0<2*e := by omega
  have ht := (mem_roots hp).mp (double_root he (Phase.target_pow he))
  have h₁ : 1∈triple e v := by
    rw [triple_layers hd]
    exact mem_union_right _ (target_inside he)
  have h₂ : Phase.target e∉triple e v := by
    intro hz
    have h' := (triple_slice he v).subset (in_slice.mpr ⟨hz,ht⟩)
    exact (mem_erase.mp h').1 rfl
  have h₃ : a∈triple e v := by
    simpa using (flip_at ha).mp (hf.symm.subset h₁)
  have hm : a^(2*e)=1 := by
    rw [triple_layers hd] at h₃
    rcases mem_union.mp h₃ with hx|hx
    · exfalso
      apply h₂
      apply hf.subset
      apply (flip_at ha).mpr
      rw [triple_layers hd]
      apply mem_union_left
      rwa [mem_lift hp,div_pow,ht,div_one,←mem_lift hp]
    exact (mem_roots hp).mp (mem_erase.mp hx).2
  have hg := congrArg (proj (2*e)) hf
  rw [projected_flip,hm,triple_projection he hv,three_arc] at hg
  have hy : 1/v∈({1,v,v^2}:Finset ℂ) := hg.subset
    (mem_image_of_mem (1/·) (by simp : v∈({1,v,v^2}:Finset ℂ)))
  simp only [mem_insert,mem_singleton,div_eq_iff (unit_ne hv)] at hy
  rcases hy with hy|hy|hy
  · apply hd 1 (by decide) (by decide)
    simpa using hy.symm
  · exact hd 2 (by decide) (by decide) (by rw [pow_two];exact hy.symm)
  exact hd 3 (by decide) (by decide) (by rw [pow_succ];exact hy.symm)

theorem TripleForm.asymmetric (w : TripleForm T e) (he : 0<e) : ¬Reflected T := by
  obtain ⟨a,v,ha,hv,hd,rfl⟩ := w
  rw [reflected_rotated (unit_ne ha)]
  exact triple_asymmetric he hv hd

theorem fringe_symmetric (hh : 0<h) (r : ℕ) : Reflected (fringe h r) := by
  refine ⟨1,one_ne_zero,?_⟩
  rw [fringe_eq hh]
  ext x
  simp only [flip_at one_ne_zero,mem_sdiff,mem_erase,mem_roots hh,
    mem_roots (show 0<h*(2*r+1) by positivity),one_div,inv_pow,Ne,inv_eq_one]

theorem RotatedFringe.symmetric (w : RotatedFringe T h r) (hh : 0<h) : Reflected T := by
  obtain ⟨a,ha,rfl⟩ := w
  exact (fringe_symmetric hh r).rotate (unit_ne ha)

end Directions.Corona
