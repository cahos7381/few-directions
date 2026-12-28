module

public import Directions.NearMinimum.CompleteObs
public import Directions.NearMinimum.ExtraRowsDense

/-!
# Selecting disjoint pairs of oriented rows
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace ManyRim

open Views Views.Spread Observers LinearBound CompleteViews RimRows
open scoped Classical

variable {P A B X Y S E U W : Finset ℂ} {a b : Tri} {x y z p q u v : ℂ}
    {I J M : Finset ℕ} {T : ℕ → Tri} {i j n m r D H L N Q C k t s d h g l : ℕ}
    {V Z : Finset (ℂ × ℂ)} {e e' : ℂ × ℂ}
theorem enumerate (S : Finset (ℂ × ℂ)) :
    ∃ g : ℕ → ℂ × ℂ, Set.InjOn g ↑(range S.card) ∧ (range S.card).image g=S := by
  let g (i : ℕ) := if hi : i<S.card then (S.equivFin.symm ⟨i,hi⟩).val else 0
  have h (i) (hi : i ∈ range S.card) :
      g i = (S.equivFin.symm ⟨i,mem_range.mp hi⟩).val := dite_eq_left _
  have hu : Set.InjOn g ↑(range S.card) := by
    intro i hi j hj he
    rw [h i hi,h j hj] at he
    exact congrArg Fin.val (S.equivFin.symm.injective (Subtype.ext he))
  refine ⟨g,hu,eq_of_subset_of_card_le (image_subset_iff.mpr ?_) ?_⟩
  · intro i hi
    rw [h _ hi]
    exact Subtype.property _
  rw [card_image_of_injOn hu,card_range]


def flip (e : ℂ × ℂ) := (e.1,-e.2)
def mirror (V : Finset (ℂ × ℂ)) := V ∪ V.image flip

def row (v : ℂ) (e : ℂ × ℂ) : Tri := ⟨e.2,e.1*e.2,v*e.2⟩

theorem row_inj (hv : e.2 ≠ 0) (he : row v e = row v e') : e=e' := by
  have h₁ : e.2=e'.2 := congrArg Tri.a he
  have h₂ : e.1*e.2=e'.1*e'.2 := congrArg Tri.b he
  rw [← h₁] at h₂
  exact Prod.ext (mul_right_cancel₀ hv h₂) h₁

theorem mirrored (hs : SymmetricAtZero S) (hz : 0 ∉ S)
    (ht : Even r) (hl : r ≤ U.card*S.card) :
    ∃ V, mirror V ⊆ U ×ˢ S ∧ (mirror V).card=r ∧ r=2*V.card := by
  obtain ⟨m,hm⟩ := ht
  obtain ⟨A,ha,hi,he⟩ := representatives S (le_refl _)
  have hj : m ≤ (U ×ˢ A).card := by
    rw [card_product,he]
    have hu := Nat.mul_le_mul_left U.card (pairs_card S)
    linarith
  obtain ⟨V,hv,hc⟩ := exists_subset_card_eq hj
  have hw : mirror V ⊆ U ×ˢ S := by
    apply union_subset (hv.trans (product_subset_product (Subset.refl _) ha))
    apply image_subset_iff.mpr
    intro e he
    obtain ⟨hx,hy⟩ := mem_product.mp (hv he)
    exact mem_product.mpr ⟨hx,hs _ (ha hy)⟩
  have hf : Function.Injective flip := by
    intro a b he
    have hs := congrArg Prod.fst he
    have ht := congrArg Prod.snd he
    exact Prod.ext hs (neg_inj.mp ht)
  have hd : Disjoint V (V.image flip) := by
    apply disjoint_left.mpr
    intro e he ht
    obtain ⟨f,hf,rfl⟩ := mem_image.mp ht
    have h₁ : -f.2 ∈ A := (mem_product.mp (hv he)).2
    have h₂ := (mem_product.mp (hv hf)).2
    exact hz (neg_eq_self.mp (hi h₁ h₂ (neg_sq ..)) ▸ ha h₂)
  refine ⟨V,hw,?_,by omega⟩
  rw [mirror,card_union_of_disjoint hd,card_image_of_injective _ hf,hc,hm]

end ManyRim

end Directions
