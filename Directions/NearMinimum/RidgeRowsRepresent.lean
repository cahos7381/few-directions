module

public import Directions.NearMinimum.RidgeRowsSymmetric

/-!
# Representatives and common rotations of all three vertices
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace CompleteViews

open Views Views.Spread Observers LinearBound CompleteViews Corners
open scoped Classical

variable {P A B X Y S E U W : Finset ℂ} {a b : Tri} {x y z p q u v : ℂ}
    {I J M : Finset ℕ} {T : ℕ → Tri} {i j n m r D H L N Q C k t s d g l : ℕ}
    {f : ℂ → Prop} {F : PlaneMap} {e e' : ℕ × ℂ}
    {R R' : Finset Color}

variable {G : Type*} [CommGroup G] {α β γ δ : G}
namespace Board
variable {e₀ : G × G} {w₀ : Color}
open scoped Pointwise
variable {A' B' Y' X' W' S' : Finset G} {a' b' x' y' z' : G}

theorem representatives_of (c : Duo.Parameters P G) (I : Finset ℕ) (T : ℕ → Tri) :
    ∃ M ⊆ I, M.card ≤ (labels c I T).card ∧
      ∀ i ∈ I, ∃ j ∈ M, profile c (T i) = profile c (T j) := by
  have hh (e) : ∃ j, e ∈ labels c I T → j ∈ I ∧ profile c (T j)=e := by
    by_cases h : e ∈ labels c I T
    · obtain ⟨j,hj,hj'⟩ := mem_image.mp h
      exact ⟨j,fun _ => ⟨hj,hj'⟩⟩
    exact ⟨0,fun h' => (h h').elim⟩
  choose f hf using hh
  refine ⟨_,image_subset_iff.mpr (fun _ h => (hf _ h).1),card_image_le,?_⟩
  intro i hi
  have hm : profile c (T i) ∈ labels c I T := mem_image_of_mem _ hi
  exact ⟨_,mem_image_of_mem _ hm,(hf _ hm).2.symm⟩

theorem scale_proportional (c : Duo.Parameters P G) (he : profile c a=profile c b)
    (hα : α*c.point b.a=c.point a.a) :
    α*c.point b.b=c.point a.b ∧ α*c.point b.c=c.point a.c := by
  have h₁ := div_eq_div_iff_mul_eq_mul.mp (congrArg Prod.fst he)
  have h₂ := div_eq_div_iff_mul_eq_mul.mp (congrArg Prod.snd he)
  change c.point a.b*c.point b.a=c.point b.b*c.point a.a at h₁
  change c.point a.c*c.point b.a=c.point b.c*c.point a.a at h₂
  rw [←hα] at h₁ h₂
  constructor
  · apply mul_right_cancel (b:=c.point b.a)
    rw [h₁];ac_rfl
  apply mul_right_cancel (b:=c.point b.a)
  rw [h₂];ac_rfl

variable (cfg : Config P I T) (c : Duo.Parameters P G)
include cfg

theorem rotate_class (hsq : SquareBound G) (hs : Ample P I D)
    (hc : (colors P I T).card ≤ D*P.card) (ha : a' ∈ points c)
    (hi : i ∈ I) (hj : j ∈ I) (he : profile c (T i)=profile c (T j)) :
    ∃ u ∈ periods (points c) a',
      u*c.point (T j).a=c.point (T i).a ∧
      u*c.point (T j).b=c.point (T i).b ∧ u*c.point (T j).c=c.point (T i).c := by
  let e := profile c (T j)
  have h₀ := constant cfg c hsq hs hc (show e ∈ labels c I T from mem_image_of_mem _ hj)
  have hb := h₀ (c.point (T j).a) (mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,rfl⟩,rfl⟩)
  have hx := h₀ (c.point (T i).a) (mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,he⟩,rfl⟩)
  let u := (c.point (T j).a)⁻¹*c.point (T i).a
  have ht : u*c.point (T j).a=c.point (T i).a := by
    unfold u
    rw [mul_comm _ (c.point (T j).a),mul_inv_cancel_left]
  refine ⟨u,?_,ht,scale_proportional c he ht⟩
  rw [period_mem ha]
  unfold u
  rw [←translate_trans,hx,←hb,translate_trans,inv_mul_cancel,translate_one]


end Board

end CompleteViews

end Directions
