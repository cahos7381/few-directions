module

public import Directions.Conic.PetalPeriod

/-!
# An adjacent pair meets every complete orbit of labels
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Petals

open scoped Classical Pointwise
open Wiring Turn Phase Shapes
variable {P Q R S V W : Finset ℂ} {F L : PlaneMap} {A B C X Y H : Finset ℂˣ}
    {s t d x y z v w : ℂˣ} {a b : ℝ} {g p q u : ℂ}
    {i j k l n h m r N : ℕ}


/-- Every orbit of the rotation contained in the label set passes through s. -/
def Crosses (B : Finset ℂˣ) (s d : ℂˣ) :=
  ∀ C⊆B, C.Nonempty → (∀ x∈C, x/d∈C) → s∈C

theorem crosses (hP : Regular P) (hs : coords A ⊆ P.image F)
    (hu : UnitSet (coords A)) (ha : At P i a) (hb : At P (i+1) b) :
    Crosses (restricted A) (label F a) (label F b/label F a) := by
  intro C hc hne hd
  by_contra hn
  let s := label F a
  change s∉C at hn
  let d := label F b/s
  let f := fun z : ℂˣ => value (vec F a) (vec F b) (↑(z/s) : ℂ)
  obtain ⟨x,hx,hm⟩ := C.exists_max_image f hne
  have h₁ : x/s≠1 := fun h => hn (div_eq_one.mp h ▸ hx)
  have h₂ : x/s≠d := by
    intro h
    have he : x/d=s := by rw [←h,div_div_cancel]
    exact hn (he ▸ hd x hx)
  have hh : s*(x/s)∈restricted A := by rw [mul_div_cancel];exact hc hx
  have hr := rises hP hs hu ha hb h₁ h₂ hh
  have hw : f x<f (x/d) := by unfold f; rw [div_right_comm x d s];exact hr
  exact hw.not_ge (hm (x/d) (hd _ hx))

namespace Completion
variable (o : Completion A H X)
include o

theorem outside (hc : Crosses (A*A) s d) (hb : H.card<(A*A).card) : d∉H := by
  intro hd
  have he (z) (hz : z∈A*A) : translate z H=translate s H := by
    apply Eq.symm
    apply o.group.coset_eq
    apply hc _ ((translate_subset_mul hz).trans o.stable.subset) (o.group.nonempty.image _)
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_translate_iff.mp hx
    rw [mul_div_assoc]
    exact mem_translate (o.group.div_mem hy hd)
  have hl : A*A⊆translate s H := fun z hz => (he z hz).subset (self_mem_translate o.group.one_mem)
  exact hb.not_ge ((card_le_card hl).trans_eq (card_translate ..))

theorem no_cycle (hc : Crosses (A*A) s d) (hb : H.card<(A*A).card)
    (ht : C⊆X) (hd : ∀ x∈C, x/d∈C) : ¬C.Nonempty := by
  intro hne
  have hh : X.card≤C.card := by
    apply card_le_card_of_injOn (fun z => s/z) _ (div_right_injective.injOn)
    intro x hx
    have hz : s∈translate x C := by
      apply hc _ (((translate_subset_mul hx).trans
        (mul_subset_mul (Subset.refl _) ht)).trans o.product.subset) (hne.image _)
      intro z hz
      obtain ⟨y,hy,rfl⟩ := mem_translate_iff.mp hz
      rw [mul_div_assoc]
      exact mem_translate (hd _ hy)
    obtain ⟨y,hy,rfl⟩ := mem_translate_iff.mp hz
    change x*y/x∈C
    rwa [mul_div_cancel_left]
  have he := eq_of_subset_of_card_le ht hh
  subst C
  have h : d⁻¹∈H := o.symmetry (by
    intro x hx
    rw [mul_comm,←div_eq_mul_inv]
    exact hd _ hx)
  exact o.outside hc hb (by simpa using o.group.inv_mem h)

end Completion

end Turn.Petals

end Directions
