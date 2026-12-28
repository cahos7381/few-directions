module

public import Directions.Conic.JetCouple

/-!
# Simultaneous extension and uniqueness of the largest completion
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Jet

open scoped Classical
open Wiring Corners Polynomial
variable {P A B V U : Finset ℂ} {x y z p q a b c : ℂ} {t u d h : ℝ}
  {m n k i j l r s : ℕ} {D E : Finset ℝ} {F G H : ℝ[X]}

theorem old (hp : General P) (hq : q∈P) : grows P q := by
  simp [grows,insert_eq_of_mem hq,hp]

theorem persistent (hp : General P) (ha : grows P a) (hg : grows P q)
    (hn : 2≤P.card) (hl : 2*slack P ≤ P.card) : grows (insert a P) q := by
  by_cases hx : a∈P
  · rwa [insert_eq_of_mem hx]
  by_cases hy : q∈insert a P
  · exact old ha.1 hy
  rw [mem_insert,not_or] at hy
  exact compatible hp hx hy.2 ha hg hy.1 hn hl

theorem joint (hp : General P) (hn : 2≤P.card) (hl : 2*slack P≤P.card)
    (h : ∀ x∈A,grows P x) : General (A∪P) ∧ codes (A∪P)=codes P := by
  induction A using Finset.induction_on generalizing P with
  | empty => simpa
  | @insert a A _ ih =>
    have ha := h a (mem_insert_self ..)
    have hw (x : ℂ) (hx : x∈A) := persistent hp ha (h x (mem_insert_of_mem hx)) hn hl
    have hc := card_le_card (subset_insert a P)
    have hd : 2*slack (insert a P) ≤ (insert a P).card := by
      by_cases h : a∈P
      · rwa [insert_eq_of_mem h]
      rw [slack_up h ha (by omega)]
      omega
    obtain ⟨hg,hc'⟩ := ih ha.1 (by omega) hd hw
    rw [insert_union,←union_insert]
    exact ⟨hg,hc'.trans ha.2⟩

theorem limit (hp : General P) : P.card ≤ (codes P).card+1 := by
  obtain ⟨L,h⟩ := shear_separates P
  have he := Turn.lower (show Regular (P.image L) from ⟨hp.image_affine L,h⟩)
  rwa [card_image_of_injective _ L.injective,card_lines_affine,card_lines] at he

def complete (P A : Finset ℂ) :=
  P⊆A ∧ General A ∧ codes A=codes P ∧ (∀ x,x∈A ↔ grows P x)

theorem completion (hp : General P) (hn : 2≤P.card) (hl : 2*slack P≤P.card) :
    ∃! A : Finset ℂ, complete P A := by
  let S : Set ℂ := {x | grows P x}
  have hs : S.Finite := by
    by_contra h
    obtain ⟨T,ht,he⟩ := (Set.not_finite.mp h).exists_subset_card_eq ((codes P).card+2)
    obtain ⟨hg,hc⟩ := joint hp hn hl (A:=T) (fun _ hx => ht hx)
    have hm := limit hg
    rw [hc] at hm
    have := card_le_card (show T⊆T∪P from subset_union_left)
    omega
  let A := hs.toFinset
  have ha (x : ℂ) : x∈A ↔ grows P x := hs.mem_toFinset
  have hu : P⊆A := fun x hx => (ha x).mpr (old hp hx)
  have hc := joint hp hn hl (A:=A) (fun x hx => (ha x).mp hx)
  rw [union_eq_left.mpr hu] at hc
  refine ⟨A,⟨hu,hc.1,hc.2,ha⟩,?_⟩
  intro B hb
  ext x
  exact (hb.2.2.2 x).trans (ha x).symm

end Jet

end Directions
