module

public import Directions.NearMinimum.CompleteObsSelect

/-!
# A single rotation orbit of ordered triangles
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace RimRows

open Views.Spread LinearBound CompleteViews
open scoped Classical

variable {P A B X Y S : Finset ℂ} {a b : Tri} {x y z p q u v w : ℂ}
    {I J : Finset ℕ} {T : ℕ → Tri} {i j n m r h D H L N Q C k t s d g : ℕ}

structure Rows (h : ℕ) (I : Finset ℕ) (T : ℕ → Tri) : Prop where
  pos : 0<h
  many : 7 ≤ I.card
  proper : ∀ i ∈ I, (T i).Proper (poly h)
  injective : Set.InjOn (fun i => (T i).a) ↑I
  signs : SymmetricAtZero (CompleteViews.roots I T)
  orbit : ∃ u v, u ∈ poly h ∧ v ∈ poly h ∧
    ∀ i ∈ I, (T i).b=u*(T i).a ∧ (T i).c=v*(T i).a

theorem choose_avoiding (hh : 7 ≤ h) (he : Even h) (hr : r+6*B.card ≤ h) (hs : Even r)
    (ht : 7 ≤ r) : ∃ I T, Rows h I T ∧ I.card=r ∧ ∀ i ∈ I, Disjoint (T i).pts B := by
  have hp : 0<h := by omega
  have hu : 1 < ((poly h).erase 1).card := by
    have := card_erase_add_one (one_mem_roots hp)
    rw [card_roots hp] at this
    unfold poly
    omega
  obtain ⟨u,hu,v,hv,huv⟩ := one_lt_card.mp hu
  obtain ⟨h₁,h₂⟩ := mem_erase.mp hu
  obtain ⟨h₃,h₄⟩ := mem_erase.mp hv
  let F := B ∪ B.image (· / u) ∪ B.image (· / v)
  have hh' : F.card ≤ 3*B.card := by
    have hF : F.card ≤ B.card+B.card+B.card :=
      (card_union_le ..).trans (Nat.add_le_add ((card_union_le ..).trans
        (Nat.add_le_add_left card_image_le _)) card_image_le)
    omega
  obtain ⟨S,hS,hneg,hc,hdis⟩ := select_signs hp he (by omega : r+2*F.card ≤ h) hs
  obtain ⟨g,hg,hi⟩ := enumeration S
  let J := range S.card
  have hn : J.card = r := (card_range _).trans hc
  let T := fun i => (⟨g i,u*g i,v*g i⟩ : Tri)
  refine ⟨J,T,⟨hp,by omega,?_,hg,?_,u,v,h₂,h₄,fun _ _ => ⟨rfl,rfl⟩⟩,hn,?_⟩
  · intro i hx
    have ha : g i ∈ poly h := hS (hi ▸ mem_image_of_mem g hx)
    have hz := unit_ne (roots_unit hp ha)
    refine ⟨ha,mul_mem_roots hp h₂ ha,mul_mem_roots hp h₄ ha,?_,?_,?_⟩
    · exact fun he => h₁ (mul_right_cancel₀ hz (he.symm.trans (one_mul _).symm))
    · exact fun he => h₃ (mul_right_cancel₀ hz (he.symm.trans (one_mul _).symm))
    exact fun he => huv (mul_right_cancel₀ hz he)
  · change SymmetricAtZero ((range S.card).image g)
    rwa [hi]
  intro i hx
  apply disjoint_left.mpr
  intro z hz hZ
  apply disjoint_left.mp hdis (show g i ∈ S from hi ▸ mem_image_of_mem g hx)
  simp only [T,Tri.pts,mem_insert,mem_singleton] at hz
  rcases hz with rfl|rfl|rfl
  · exact mem_union_left _ (mem_union_left _ hZ)
  · exact mem_union_left _ (mem_union_right _ (mem_image.mpr
      ⟨_,hZ,mul_div_cancel_left₀ _ (unit_ne (roots_unit hp h₂))⟩))
  exact mem_union_right _ (mem_image.mpr
    ⟨_,hZ,mul_div_cancel_left₀ _ (unit_ne (roots_unit hp h₄))⟩)

theorem choose_rows (hh : 7 ≤ h) (he : Even h) (hr : r ≤ h) (hs : Even r)
    (ht : 7 ≤ r) : ∃ I T, Rows h I T ∧ I.card=r := by
  obtain ⟨I,T,h₁,h₂,_⟩ := choose_avoiding (B:=∅) hh he (by simpa using hr) hs ht
  exact ⟨I,T,h₁,h₂⟩

namespace Rows
variable (rows : Rows h I T)
include rows

theorem config (hp : General P) (hs : poly h ⊆ P) : Config P I T where
  gen := hp
  proper i hi := by
    obtain ⟨ha,hb,hc,he⟩ := rows.proper i hi
    exact ⟨hs ha,hs hb,hs hc,he⟩
  unique _ hi _ hj he := rows.injective hi hj (congrArg Tri.a he)

end Rows

end RimRows

end Directions
