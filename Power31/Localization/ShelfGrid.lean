/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Localization.ShelfWords
public import Power31.Localization.ShelfWaste

/-!
# Localizing the selected pairs and applying the three-ray inverse theorem
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.BandGap.Lift.Shelves

open Wiring Rank.Projection Angles
variable {P U V : Finset ℂ} {C H R L M B S K D q n i j t t₁ t₂ a b k : ℕ}
  {x y z u v : ℂ} {up : Bool} {e : ℂ × ℂ} {E : Finset (ℂ × ℂ)}


def Good (P : Finset ℂ) (S K C L M H : ℕ) (up : Bool) (e : ℂ × ℂ) :=
  Double P S L M H up e ∧ Short P K e ∧ ¬border S H (tick P e.1 e.2) ∧
  ¬spill P S L M (tick P e.1 e.2/S) e.1 ∧ ¬Heavy P S C e ∧ ¬Heavy P S C e.swap

theorem Good.record (hc : Rank.Projection.Clean P) (hs : 0 < S)
    (h : Good P S K C L M H up e) (hk : key P S e = (k,b)) :
    Word P H (firstRay P S L M k up) (secondRay P S L M k up) e := by
  obtain ⟨hw,he,hb,hp,_⟩ := h
  have ht : tick P e.1 e.2/S = k := (Prod.mk.inj hk).1
  rw [ht] at hp
  exact to_word hc hs he.1 ht hw hb (not_not.mp hp)

theorem anchored_grid (q C H : ℕ) :
    ∃ R, 0 < R ∧ ∀ {P : Finset ℂ} {S K B D L M : ℕ} {up : Bool} {E : Finset (ℂ × ℂ)},
      Rank.Projection.Clean P → LineBound P B → (lines P).card ≤ D*P.card →
      R*(B+1)^(Rich.power R+1) < S → SmallTraces P S R → S ≤ P.card →
      (∀ e ∈ E, Good P S K C L M H up e) → q*E.card ≤ 2*(D+1)*P.card^2 := by
  obtain ⟨R,hR,h⟩ := few_words q (4*C+1) H
  refine ⟨R,hR,?_⟩
  intro P S K B D L M up E hc hp hd ht hg hn he
  have hs : 0 < S := by omega
  let Z := bins (lines P).card S ×ˢ bins P.card S
  have hz : (E.filter fun e => key P S e ∈ Z) = E := by
    apply filter_true_of_mem
    intro e hh
    exact key_mem hc (he _ hh).2.1 _
  calc
    q*E.card = q*∑ a ∈ Z, (E.filter fun e => key P S e = a).card := by
      rw [sum_card_fiberwise_eq_card_filter,hz]
    _ ≤ ∑ _a ∈ Z, S^2 := by
      rw [mul_sum]
      apply sum_le_sum
      rintro ⟨k,b⟩ _
      apply le_of_lt
      apply h (f:=firstRay P S L M k up) (g:=secondRay P S L M k up) (k:=k)
        hc hp (filter_subset ..) (box_size hc S C k b) ht hg
      · intro e hh
        obtain ⟨hh,hk⟩ := mem_filter.mp hh
        obtain ⟨_,hf,_,_,h₁,h₂⟩ := he e hh
        exact boxed hc hs hf.1 hk h₁ h₂
      · intro e hh
        obtain ⟨hh,hk⟩ := mem_filter.mp hh
        exact (he e hh).record hc hs hk
      intro e hh
      exact (Prod.mk.inj (mem_filter.mp hh).2).1
    _ = ((bins (lines P).card S).card*S)*((bins P.card S).card*S) := by
      unfold Z
      rw [sum_const,smul_eq_mul,card_product]
      ring
    _ ≤ ((D+1)*P.card)*((1+1)*P.card) :=
      Nat.mul_le_mul (bins_size hd hn) (bins_size (by rw [one_mul]) hn)
    _ = _ := by ring

end Directions.BandGap.Lift.Shelves
