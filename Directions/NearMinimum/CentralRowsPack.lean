module

public import Directions.NearMinimum.CentralRowsSparse

/-!
# Selecting a nearly exhaustive family of rows through one first vertex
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

def pureRows (P X : Finset ℂ) (I : Finset ℕ) (T : ℕ → Tri) :=
  colors P (contained I T X) T

theorem included (hj : J ⊆ I) : colors P J T ⊆ colors P I T := by
  intro w hw
  obtain ⟨e,he,rfl⟩ := mem_image.mp hw
  obtain ⟨hi,hp,hn⟩ := at_row.mp he
  exact in_colors (hj hi) hp hn

namespace Focus
variable (F₀ : Focus P X I T D Q)
include F₀

theorem scarce (c : Chart X G) (hn : 8 ≤ P.card) (hi : i ∈ I)
    (hm : i ∉ contained I T X) (hD : 0<D) :
    (pureRows P X I T).card ≤ (D-1)*P.card+4*D+4 := by
  have h₁ := F₀.few_mixed c hn (Subset.refl _) hi hm
  have h₂ := F₀.card
  have h₃ := F₀.base_lower hi
  have h₄ := card_union_add_card_inter (base X (T i)) (colors P (contained I T X) T)
  have h₅ := (card_le_card (union_subset (F₀.base_sub hi)
    (included (filter_subset _ I : contained I T X ⊆ I)))).trans F₀.colors_le
  have he : (D-1)*P.card+P.card=D*P.card := by rw [←add_one_mul,Nat.sub_add_cancel (show 1≤D by omega)]
  change (base X (T i) ∪ colors P (contained I T X) T).card ≤ D*P.card at h₅
  unfold pureRows
  omega

theorem bunch (hD : 0<D) (hn : 8+6*D ≤ P.card) (hr : (D-1)*P.card ≤ I.card)
    (c : Chart X G) :
    ∃ M ⊆ contained I T X, M.card ≤ D ∧
      (pureRows P X I T).card ≤ M.card*P.card+4*D+4 ∧
      ∃ b ∈ X, ∀ i ∈ M, (T i).a=b := by
  let J := contained I T X
  have hj : 0<J.card := Nat.pos_of_mul_pos_left (lt_of_lt_of_le (show 0<P.card by omega) F₀.many)
  have hx := F₀.card
  have hu (i) (hi : i ∈ J) : (T i).a ∈ X := (mem_filter.mp hi).2 (by simp [Tri.pts])
  suffices ∃ l, l+1 ≤ D ∧ l*X.card < J.card ∧
      (pureRows P X I T).card ≤ (l+1)*P.card+4*D+4 by
    obtain ⟨l,hl,hj',hc⟩ := this
    obtain ⟨M,hm,he,hf⟩ := many_first hu hj'
    obtain ⟨i,hi⟩ := card_pos.mp (show 0<M.card by omega)
    exact ⟨M,hm,he ▸ hl,by rwa [he],_,hu _ (hm hi),fun _ h => hf _ h _ hi⟩
  by_cases h : I ⊆ J
  · have h₁ : (D-1)*X.card < J.card := by
      rcases Nat.eq_zero_or_pos (D-1) with he|he
      · simpa [he] using hj
      exact (Nat.mul_lt_mul_of_pos_left (by omega : X.card<P.card) he).trans_le
        (hr.trans (card_le_card h))
    refine ⟨D-1,by omega,h₁,?_⟩
    have hf : pureRows P X I T ⊆ colors P I T := included (filter_subset ..)
    have hh := (card_le_card hf).trans F₀.colors_le
    rw [Nat.sub_add_cancel (show 1≤D by omega)]
    omega
  obtain ⟨i,hi,hm⟩ := not_subset.mp h
  have hs := F₀.scarce c (by omega) hi hm hD
  refine ⟨D-2,by omega,?_,hs.trans (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.mul_le_mul_right _ (by omega)) _) _)⟩
  by_cases h : D≤1
  · simpa [show D-2=0 by omega] using hj
  have h₁ : (D-2)*P.card+P.card=(D-1)*P.card := by rw [←add_one_mul,show D-2+1=D-1 by omega]
  have h₂ : I.card ≤ J.card+6*D := by
    have ht := card_sdiff_add_card_eq_card F₀.sub
    have hh := F₀.cfg.loss (by omega) F₀.colors_le X
    rwa [show (P \ X).card=1 by omega,one_mul] at hh
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (show X.card≤P.card by omega)) (by omega)

end Focus

end CompleteViews

end Directions
