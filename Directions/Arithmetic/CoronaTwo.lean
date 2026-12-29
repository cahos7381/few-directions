module

public import Directions.Arithmetic.CoronaCross

/-!
# Exactly two missing squares at the critical size
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Critical

open scoped Classical Pointwise
open Wiring Turn Phase Signed Turn.Petals Turn.Shapes
variable {P Q S V R : Finset ℂ} {F L : PlaneMap}
    {A B C X Y H U W T : Finset ℂˣ} {x y z p q a b c d w v t u : ℂˣ}
    {g α β : ℂ} {i j k l h n m N r : ℕ}


theorem projection_unit (ha : UnitSet (coords A)) : UnitSet (coords (Signed.diagonal A)) := by
  intro u hu
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hu
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
  rw [Units.val_mul,norm_mul,ha _ (mem_coords.mpr hv),one_mul]

theorem project_unique (hm : c*c∈missing A)
    (hx : x∈Signed.diagonal A) (hy : y∈Signed.diagonal (both A))
    (he : x*y=(c*c)*(c*c)) : x=c*c ∧ y=c*c := by
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
  change v*v*(w*w)=(c*c)*(c*c) at he
  rw [mul_mul_mul_comm] at he
  have hvv : v*v=c*c := by
    rcases sq_choice he with ht|ht
    · have hh := eq_of_missing hv (in_both.mp hw).1 (ht.symm ▸ hm)
      rwa [←hh] at ht
    have ht' : v*(-w)=c*c := by rw [mul_neg,ht,neg_neg]
    have hh := eq_of_missing hv (in_both.mp hw).2 (ht'.symm ▸ hm)
    rwa [←hh] at ht'
  rw [←mul_mul_mul_comm,hvv] at he
  exact ⟨hvv,mul_left_cancel he⟩

theorem project_distinct (hx : x∈Signed.diagonal A) (hy : y∈Signed.diagonal (both A))
    (hne : x≠y) : x*y∈Signed.diagonal (both (restricted A)) := by
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
  refine mem_image.mpr ⟨v*w,in_both.mpr ⟨?_,?_⟩,mul_mul_mul_comm ..⟩
  · exact mul_mem_restricted hv (in_both.mp hw).1 (fun he => hne (he ▸ rfl))
  rw [←mul_neg]
  exact mul_mem_restricted hv (in_both.mp hw).2
    (fun he => hne (by change v*v=w*w;rw [he,neg_mul_neg]))

namespace EdgeCase
variable (e : EdgeCase A)
include e

theorem dense : A.card≤(Signed.diagonal (both (restricted A))).card+3 := by
  obtain ⟨z,hz⟩ := e.misses
  obtain ⟨x,hx,rfl⟩ := exists_square_of_missing hz
  rw [double_count A]
  exact nested (projection_unit e.unit) (image_mono _ (filter_subset ..))
    (mem_image_of_mem _ (in_both.mpr ⟨hx,e.paired hx hz⟩))
    (fun _ hu _ hv => project_unique hz hu hv)
    (fun _ hu _ hv => project_distinct hu hv)

theorem two : (missing A).card=2 := by
  have hs : (missing A).image Neg.neg ⊆ restricted A \ both (restricted A) := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    refine mem_sdiff.mpr ⟨e.opposite hz,fun he => (mem_sdiff.mp hz).2 ?_⟩
    simpa using (in_both.mp he).2
  have h := card_le_card hs
  rw [card_image_of_injective _ neg_injective,card_sdiff_of_subset (show both (restricted A)⊆restricted A from filter_subset ..)] at h
  have := (CompleteViews.Rates.circle_missing e.unit e.misses).2
  have := missing_card A
  have := e.dense
  have := both_card (restricted A)
  have := e.size
  omega

theorem size_full : (A*A).card+2=2*A.card := by
  have := missing_card A
  have := e.size
  have := e.two
  omega

end EdgeCase

end Turn.Critical

end Directions
