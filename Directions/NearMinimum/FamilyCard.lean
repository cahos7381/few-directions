module

public import Directions.NearMinimum.ConvexSpectrum
public import Directions.NearMinimum.MovingTriangle

/-!
# Affine classes of families with one or more moving points

It suffices to retain a fixed spanning subset and one marked point
whose position alone determines the parameter. Labels are forgotten
in the affine classes.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Moving

open Cardinal

variable {A : Finset ℂ} {n k m : ℕ}

theorem multi_upper_card (n k m : ℕ) : Cardinal.mk (multiClasses n k m) ≤ 𝔠 := by
  have hs : multiClasses n k m ⊆ Set.range affineClass := by
    rintro _ ⟨P,_,_,_,_,rfl⟩
    exact ⟨P,rfl⟩
  exact (mk_le_mk_of_subset hs).trans (mk_range_le.trans
    (by rw [mk_finset_of_infinite,mk_complex]))

theorem finite_marked {ι : Type} (hA : affineSpan ℝ (A : Set ℂ) = ⊤)
    (P : Finset ℂ) (g : ι → ℂ) (B : ι → Finset ℂ) (hi : Function.Injective g)
    (hs : ∀ i, A ⊆ B i) (hg : ∀ i, g i ∈ B i) (he : ∀ i, affineClass (B i) = affineClass P) :
    Finite ι := by
  classical
  choose F hF using fun i => affineClass_eq_iff.mp (he i)
  let restrict (i : ι) (a : A) : P :=
    ⟨F i a,by rw [←hF i];exact mem_image_of_mem _ (hs _ a.property)⟩
  let mark (i : ι) : P := ⟨F i (g i),by rw [←hF i];exact mem_image_of_mem _ (hg i)⟩
  refine Finite.of_injective (fun i => (restrict i,mark i)) ?_
  intro i j hij
  have h : F i = F j := by
    apply AffineEquiv.toAffineMap_injective
    apply AffineMap.ext_on hA
    intro a ha
    exact congrArg Subtype.val (congrFun (Prod.mk.inj hij).1 ⟨a,ha⟩)
  have h' : F i (g i) = F j (g j) := congrArg Subtype.val (Prod.mk.inj hij).2
  rw [h] at h'
  exact hi ((F j).injective h')

theorem many_marked {ι : Type} {s : Set ι} (hA : affineSpan ℝ (A : Set ℂ) = ⊤)
    (hs : Cardinal.mk s = 𝔠) (f : ι → ℂ) (B : ι → Finset ℂ)
    (hi : Set.InjOn f s) (hsub : ∀ i ∈ s, A ⊆ B i) (hm : ∀ i ∈ s, f i ∈ B i)
    (he : ∀ i ∈ s, affineClass (B i) ∈ multiClasses n k m) :
    Cardinal.mk (multiClasses n k m) = 𝔠 := by
  let g : s → multiClasses n k m := fun i => ⟨_,he i i.property⟩
  have hf (C : multiClasses n k m) : Cardinal.mk (g ⁻¹' {C}) ≤ ℵ₀ := by
    obtain ⟨P,_,_,_,_,hP⟩ := C.property
    have ht : Finite ↥(g ⁻¹' {C}) := by
      apply finite_marked hA P (fun x => f (x.val : ι)) (fun x => B (x.val : ι))
      · exact fun x y h => Subtype.ext (Subtype.ext (hi x.val.property y.val.property h))
      · exact fun x => hsub _ x.val.property
      · exact fun x => hm _ x.val.property
      intro x
      have h : g x.val = C := x.property
      exact (congrArg Subtype.val h).trans hP
    exact (mk_lt_aleph0 _).le
  apply le_antisymm (multi_upper_card n k m)
  by_contra! h
  have hv := mk_le_mk_mul_of_mk_preimage_le g hf
  rw [hs] at hv
  exact (mul_lt_of_lt aleph0_lt_continuum.le h aleph0_lt_continuum).not_ge hv

theorem multi_some (hc : Cardinal.mk (multiClasses n k m) = 𝔠) : Attains n k m := by
  have h : Nonempty ↥(multiClasses n k m) := mk_ne_zero_iff.mp (hc ▸ continuum_ne_zero)
  obtain ⟨_,P,hg,hn,hk,hm,_⟩ := h
  exact ⟨P,hn,hg,hk,hm⟩

theorem span_plane (hg : General A) (ha : 3 ≤ A.card) : affineSpan ℝ (A : Set ℂ) = ⊤ :=
  interior_convexHull_nonempty_iff_affineSpan_eq_top.mp (hg.hull_interior ha)

end Moving

end Directions
