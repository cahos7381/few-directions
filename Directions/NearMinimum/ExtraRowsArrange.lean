module

public import Directions.NearMinimum.ExtraRowsSeed

/-!
# Choosing several rotation classes while avoiding a specified root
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

structure Family (h : ℕ) (U : Finset ℂ) (V : Finset (ℂ × ℂ)) (v x : ℂ) : Prop where
  pos : 0<h
  labels : ∀ e ∈ mirror V, e.1 ∈ U
  proper : ∀ e ∈ mirror V, (row v e).Proper (poly h)
  avoids : ∀ e ∈ mirror V, x ∉ (row v e).pts

theorem arrange (hh : 2*(l+2) ≤ h) (he : Even h)
    (hs : r + l*(2*(l+2)) ≤ l*h) (ht : Even r) (x : ℂ) :
    ∃ U V v, Family h U V v x ∧ U.card=l ∧ (mirror V).card=r ∧ r=2*V.card := by
  have hp : 0<h := by omega
  have hc := card_erase_add_one (one_mem_roots hp)
  rw [card_roots hp] at hc
  obtain ⟨v,hv⟩ := card_pos.mp (show 0<((poly h).erase 1).card by unfold poly;omega)
  obtain ⟨hv₁,hv₂⟩ := mem_erase.mp hv
  have hc' := card_erase_add_one hv
  obtain ⟨U,hu,hl⟩ := exists_subset_card_eq (show l ≤ (((poly h).erase 1).erase v).card
    by unfold poly at *; omega)
  let F := insert x (insert (x/v) (U.image fun u => x/u))
  have hf : F.card ≤ l+2 := by
    have h₁ := card_insert_le x (insert (x/v) (U.image fun u => x/u))
    have h₂ := card_insert_le (x/v) (U.image fun u => x/u)
    have h₃ := card_image_le (s:=U) (f:=fun u => x/u)
    unfold F
    omega
  let m := h-2*(l+2)
  obtain ⟨S,hS,hneg,hm,hdis⟩ := select_signs hp he (show m+2*F.card≤h by unfold m;omega)
    (by obtain ⟨t,ht⟩ := he;exact even_iff_two_dvd.mpr (by unfold m;omega))
  have hz : 0 ∉ S := fun h => unit_ne (roots_unit hp (hS h)) rfl
  have hlen : r ≤ U.card*S.card := by
    rw [hl,hm,show m=h-2*(l+2) from rfl,Nat.mul_sub]
    omega
  obtain ⟨V,hw,hc,hv'⟩ := mirrored hneg hz ht hlen
  refine ⟨U,V,v,⟨hp,fun _ he => (mem_product.mp (hw he)).1,?_,?_⟩,hl,hc,hv'⟩
  · intro e he
    obtain ⟨hu',ha⟩ := mem_product.mp (hw he)
    obtain ⟨huv,hu'⟩ := mem_erase.mp (hu hu')
    obtain ⟨hu₁,hu₂⟩ := mem_erase.mp hu'
    have hn := unit_ne (roots_unit hp (hS ha))
    refine ⟨hS ha,mul_mem_roots hp hu₂ (hS ha),mul_mem_roots hp hv₂ (hS ha),?_,?_,?_⟩
    · exact fun he => hu₁ (mul_right_cancel₀ hn (he.symm.trans (one_mul _).symm))
    · exact fun he => hv₁ (mul_right_cancel₀ hn (he.symm.trans (one_mul _).symm))
    exact fun he => huv (mul_right_cancel₀ hn he)
  intro e he h
  obtain ⟨hu',ha⟩ := mem_product.mp (hw he)
  have h₁ := (mem_erase.mp (mem_erase.mp (hu hu')).2).2
  apply disjoint_left.mp hdis ha
  simp only [Tri.pts,row,mem_insert,mem_singleton] at h
  simp only [F,mem_insert,mem_image]
  rcases h with h|h|h
  · exact Or.inl h.symm
  · exact Or.inr (Or.inr ⟨_,hu',by rw [h,mul_div_cancel_left₀ _ (unit_ne (roots_unit hp h₁))]⟩)
  exact Or.inr (Or.inl (by rw [h,mul_div_cancel_left₀ _ (unit_ne (roots_unit hp hv₂))]))

end ManyRim

end Directions
