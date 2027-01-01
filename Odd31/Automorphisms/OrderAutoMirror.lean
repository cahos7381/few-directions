/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Automorphisms.OrderAutoAffine

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace Symmetry

open Atlas Directions.Critical.System OrderTypes

/-! A single reflection transfers a description of positive symmetries
to one for negative symmetries. -/

variable {P Q D : Finset ℂ} {k l : ℤ} {x y : ℂ} {f g : ℂ → ℂ} {F G : PlaneMap}

theorem automorphism (F : PlaneMap) (hk : parity F=k)
    (hm : ∀ z ∈ P, F z ∈ P) : Signed P P F k := by
  subst k
  apply plane
  exact eq_of_subset_of_card_le (Finset.image_subset_iff.mpr hm)
    (by rw [card_image_of_injective _ F.injective])

theorem matrix (h : F 0 = 0) (hk : signReal (det (F 1) (F Complex.I))=k)
    (hm : ∀ z ∈ P, F z ∈ P) : Signed P P F k :=
  automorphism F ((parity_zero h).trans hk) hm

theorem first (P : Finset ℂ) : Signed P P (AffineEquiv.refl ℝ ℂ) 1 := by
  refine ⟨(AffineEquiv.refl ℝ ℂ).injective.injOn,?_,by decide,?_⟩
  · simp
  intro x _ y _ z _
  exact (one_mul _).symm

theorem Answer.reflected (h : Answer P x 1 D) (j : Signed P P F (-1)) :
    Answer P x (-1) (D.image F) := by
  constructor
  · intro f hf
    have hi := hf.comp j.inverse
    rw [show (-1:ℤ)*(-1)=1 by decide] at hi
    exact mem_image.mpr ⟨F.symm (f x),h.upper hi,F.apply_symm_apply _⟩
  intro y hy
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
  obtain ⟨G,hG,rfl⟩ := h.lower w hw
  refine ⟨G.trans F,?_,rfl⟩
  have hi := hG.comp j
  rw [one_mul] at hi
  exact hi

theorem Answer.profile (h : Answer P x 1 D) (j : Signed P P F (-1))
    (hc : Critical P) (hb : Balanced P 0) (hx : x ∈ P) (hn : x ≠ 0) :
    Profile P D.card D.card := by
  have ht := profile_of_answers hc hb hx hn h (h.reflected j)
  rwa [card_image_of_injective _ F.injective] at ht

/-- Exact positive group order can replace the upper inclusion in an answer. -/
theorem answer_of_bound (hx : x ∈ P) (hk : count P k ≤ D.card)
    (hl : ∀ y ∈ D, ∃ F : PlaneMap, Signed P P F k ∧ F x=y) :
    Answer P x k D := by
  let S := (permutations P k).image (fun e => (e ⟨x,hx⟩).val)
  have he : D=S := by
    apply eq_of_subset_of_card_le _ (Finset.card_image_le.trans hk)
    intro y hy
    obtain ⟨F,hF,rfl⟩ := hl y hy
    exact mem_image.mpr ⟨hF.permutation,hF.permutation_mem,rfl⟩
  refine ⟨?_,hl⟩
  intro f hf
  rw [he]
  exact mem_image.mpr ⟨hf.permutation,hf.permutation_mem,rfl⟩

theorem neg_image (hz : F 0=0) (x : ℂ) : F (-x) = -F x := by
  rw [affine_linear F (-x),affine_linear F x,hz,map_neg,add_zero,add_zero]

end Symmetry

end Directions.Critical
