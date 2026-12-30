module

public import Addenda.Configurations.SpanClassCount

/-!
# Affine embeddings between five-point subsets of one regular polygon
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Span

open scoped Classical Pointwise
open Wiring Turn Phase Shapes
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v d : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f N H J : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}
open Real (pi)

open Turn.Margin Turn.Rim Turn.Threshold Turn.Petals

open Turn.Rise
open Turn.DoubleArc

def isometries (N : ℕ) :=
  (roots N).image Symmetry.rotation ∪ (roots N).image Symmetry.reflection

def placements (A : Finset ℂ) (N : ℕ) :=
  (isometries N).image fun F : PlaneMap => A.image F

theorem isometry_count (hN : 0<N) : (isometries N).card=2*N := by
  have hu (x) (hx : x∈roots N) := unit_ne (roots_unit hN hx)
  have ha : Set.InjOn Symmetry.rotation ↑(roots N) := by
    intro x hx y hy h
    simpa only [Symmetry.rotation_apply (hu _ hx),Symmetry.rotation_apply (hu _ hy),
      mul_one] using congrArg (fun L : PlaneMap => L 1) h
  have hb : Set.InjOn Symmetry.reflection ↑(roots N) := by
    intro x hx y hy h
    simpa only [Symmetry.reflection_apply (hu _ hx),Symmetry.reflection_apply (hu _ hy),
      map_one,mul_one] using congrArg (fun L : PlaneMap => L 1) h
  rw [isometries,card_union_of_disjoint,card_image_of_injOn ha,card_image_of_injOn hb]
  · rw [card_roots hN,two_mul]
  apply disjoint_left.mpr
  intro F hx hy
  obtain ⟨x,hx',rfl⟩ := mem_image.mp hx
  obtain ⟨y,hy',he⟩ := mem_image.mp hy
  exact distinct_motion (hu x hx') (hu y hy') he.symm

theorem isometry_acts (hN : 0<N) (hF : F∈isometries N) (ht : S⊆roots N) :
    S.image F⊆roots N := by
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  rcases mem_union.mp hF with h|h
  · obtain ⟨u,hu,rfl⟩ := mem_image.mp h
    rw [Symmetry.rotation_apply (unit_ne (roots_unit hN hu))]
    exact mul_mem_roots hN hu (ht hx)
  obtain ⟨u,hu,rfl⟩ := mem_image.mp h
  rw [Symmetry.reflection_apply (unit_ne (roots_unit hN hu)),conj_unit (roots_unit hN (ht hx))]
  exact mul_mem_roots hN hu (inv_mem_roots hN (ht hx))

theorem isometry_of_image (hn : 5≤A.card) (hN : 0<N) (ha : A⊆roots N) (hh : A.image F⊆roots N) :
    F∈isometries N := by
  have hu : UnitSet A := fun _ hx => roots_unit hN (ha hx)
  have hv (x : ℂ) (hx : x∈A) : ‖F x‖=1 := roots_unit hN (hh (mem_image_of_mem _ hx))
  have h₀ := fixed_centre F hn hu hv
  have hz : F 1≠0 := fun h => one_ne_zero (F.injective (h.trans h₀.symm))
  obtain ⟨x,hx⟩ := card_pos.mp (show 0<A.card by omega)
  have hl := hh (mem_image_of_mem _ hx)
  have hx' := unit_ne (hu _ hx)
  rcases Symmetry.orthogonal F h₀ hn hu hv with h|h
  · have he : F x=F 1*x :=
      (congrArg (fun L : PlaneMap => L x) h).trans (Symmetry.rotation_apply hz _)
    have hc := mul_mem_roots hN hl (inv_mem_roots hN (ha hx))
    rw [he,mul_assoc,mul_inv_cancel₀ hx',mul_one] at hc
    exact mem_union_left _ (mem_image.mpr ⟨_,hc,h.symm⟩)
  have he : F x=F 1*conj x :=
    (congrArg (fun L : PlaneMap => L x) h).trans (Symmetry.reflection_apply hz _)
  have hc := mul_mem_roots hN hl (ha hx)
  rw [he,conj_unit (hu _ hx),mul_assoc,inv_mul_cancel₀ hx',mul_one] at hc
  exact mem_union_right _ (mem_image.mpr ⟨_,hc,h.symm⟩)

theorem mem_placements (hn : 5≤A.card) (hN : 0<N) (ha : A⊆roots N) :
    S∈placements A N ↔ S⊆roots N ∧ affineClass A=affineClass S := by
  rw [placements,mem_image,affineClass_eq_iff]
  constructor
  · rintro ⟨F,hF,rfl⟩
    exact ⟨isometry_acts hN hF ha,F,rfl⟩
  rintro ⟨hs,F,rfl⟩
  exact ⟨_,isometry_of_image hn hN ha hs,rfl⟩

end Turn.Span

end Directions
