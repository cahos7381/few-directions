module

public import Addenda.Results.JamisonResidueTest

/-!
# One failed rotation of the chord labels witnesses failure of the predicted order
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Missed

open scoped Classical Pointwise
open Wiring Turn Phase Shapes AngleGrid Turn.Copy
variable {P Q A S T : Finset ℂ} {x y z w g c s t u v : ℂ}
    {n m i j k l N J : ℕ} {F L : PlaneMap} {U V : ℂ → ℂ}


theorem period (hu : UnitSet A) (hx : x≠0) (h : ∀ s∈A,x*s∈A) : x^A.card=1 := by
  have hi : Function.Injective (fun y : ℂ => x*y) := fun _ _ he => mul_left_cancel₀ hx he
  have ha : A.image (fun y => x*y)=A :=
    eq_of_subset_of_card_le (image_subset_iff.mpr h)
      (by rw [card_image_of_injective _ hi])
  have h₀ : (∏ a∈A,a)≠0 := prod_ne_zero_iff.mpr fun s hs => unit_ne (hu s hs)
  have he : ∏ a∈A,a = ∏ a∈A,x*a := by
    exact (congrArg (fun S : Finset ℂ => ∏ a∈S,a) ha.symm).trans (prod_image hi.injOn)
  rw [prod_mul_distrib,prod_const] at he
  exact mul_right_cancel₀ h₀ (he.symm.trans (one_mul _).symm)

def escape (A : Finset ℂ) := ∃ x∈A,∃ s∈products A,x*s∉products A

theorem witness (hu : UnitSet A) (hm : 0<(products A).card)
    (hf : ¬FitsOrder A (products A).card) : escape A := by
  by_contra he
  unfold escape at he
  push Not at he
  have hs : A⊆roots (products A).card := fun x hx =>
    (mem_roots hm).mpr (period (prod_unit hu) (unit_ne (hu x hx)) (he _ hx))
  exact hf ⟨AffineEquiv.refl ℝ ℂ,by rw [show A.image (AffineEquiv.refl ℝ ℂ)=A from image_id];exact hs⟩

theorem all_labels (hm : 0<m) (hu : UnitSet A) (ha : A⊆roots m) (hc : (products A).card=m) :
    products A=roots m := by
  refine eq_of_subset_of_card_le ?_ (by rw [card_roots hm,hc])
  intro z hz
  obtain ⟨x,hx,y,hy,_,rfl⟩ := (mem_products hu).mp hz
  rw [mem_roots hm,mul_pow,(mem_roots hm).mp (ha hx),(mem_roots hm).mp (ha hy),one_mul]

theorem escape_iff (hu : UnitSet A) (ho : 1∈A) (hn : 5≤A.card)
    (hm : 0<(products A).card) :
    escape A ↔ ¬FitsOrder A (products A).card := by
  refine ⟨?_,witness hu hm⟩
  rintro ⟨x,hx,s,hs,he⟩ h
  have ha : A⊆roots (products A).card := by
    let I : PlaneMap := AffineEquiv.refl ℝ ℂ
    have hi : A.image I=A := image_id
    have hv := h.normal (L:=I) hm hn (by rwa [hi]) (by rwa [hi])
    rwa [hi] at hv
  have hl := all_labels hm hu ha rfl
  rw [hl,mem_roots hm] at hs he
  exact he (by rw [mul_pow,(mem_roots hm).mp (ha hx),hs,one_mul])

end Turn.Missed

end Directions
