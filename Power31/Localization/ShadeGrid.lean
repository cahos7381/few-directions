/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Localization.ShadeWords

/-!
# The global trace estimate over the entire angular and rank grid
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.BandGap.Lift.Shelves

open Wiring Wiring.Sectors Rank.Projection Angles Observers CapMarks
open _root_.Directions.BandGap.Lift.Duo
variable {Q T X Y A A₁ A₂ : Finset ℂ} {r : ℤ} {J F m l w : ℕ}
variable {P U V : Finset ℂ} {C H R L M B S K D q n i j t t₁ t₂ a b k : ℕ}
  {x y z u v : ℂ} {up : Bool} {e : ℂ × ℂ} {E : Finset (ℂ × ℂ)}


theorem shade_grid (q C H : ℕ) :
    ∃ F G N : ℕ, 0 < F ∧ 0 < G ∧
      ∀ {P : Finset ℂ} {S K B D L M : ℕ} {up : Bool} {E : Finset (ℂ × ℂ)},
      Rank.Projection.Clean P → LineBound P B → (lines P).card ≤ D*P.card →
      F*(B+1)^G < S → SmallTraces P P.card N → S ≤ P.card →
      (∀ e ∈ E, Good P S K C L M H up e) → q*E.card ≤ (2*(D+1)+1)*P.card^2 := by
  obtain ⟨F,G,N,J,t,hF,hG,h⟩ := shade_words q (4*C+1) H q
  refine ⟨F,G,N,hF,hG,?_⟩
  intro P S K B D L M up E hc hp hd ht hg hn he
  have hs : 0 < S := by omega
  obtain ⟨hl,hw⟩ := h hc hp ht hg
  let W := E \ lit P J t
  have hW (e) (h : e ∈ W) := he e (mem_sdiff.mp h).1
  have he₀ : Disjoint W (lit P J t) := disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2
  let Z := bins (lines P).card S ×ˢ bins P.card S
  have hz : (W.filter fun e => key P S e ∈ Z) = W := by
    apply filter_true_of_mem
    intro e hh
    exact key_mem hc (hW _ hh).2.1 _
  have hc₀ : q*W.card ≤ 2*(D+1)*P.card^2 := by
    calc
      q*W.card = q*∑ a ∈ Z, (W.filter fun e => key P S e = a).card := by
        rw [sum_card_fiberwise_eq_card_filter,hz]
      _ ≤ ∑ _a ∈ Z, S^2 := by
        rw [mul_sum]
        apply sum_le_sum
        rintro ⟨k,b⟩ _
        apply le_of_lt
        apply hw (f:=firstRay P S L M k up) (g:=secondRay P S L M k up) (k:=k)
          (box_within P S C k b) (box_size hc S C k b)
        · intro e hh
          obtain ⟨hh,hk⟩ := mem_filter.mp hh
          obtain ⟨_,hf,_,_,h₁,h₂⟩ := hW e hh
          exact boxed hc hs hf.1 hk h₁ h₂
        · exact he₀.mono_left (filter_subset ..)
        · intro e hh
          obtain ⟨hh,hk⟩ := mem_filter.mp hh
          exact (hW e hh).record hc hs hk
        intro e hh
        exact (Prod.mk.inj (mem_filter.mp hh).2).1
      _ = ((bins (lines P).card S).card*S)*((bins P.card S).card*S) := by
        unfold Z
        rw [sum_const,smul_eq_mul,card_product]
        ring
      _ ≤ ((D+1)*P.card)*((1+1)*P.card) :=
        Nat.mul_le_mul (bins_size hd hn) (bins_size (by rw [one_mul]) hn)
      _ = _ := by ring
  have hm := congrArg (q*·) (card_sdiff_add_card_inter E (lit P J t))
  rw [mul_add] at hm
  have hi := (Nat.mul_le_mul_left q
    (card_le_card (inter_subset_right (s₁:=E) (s₂:=lit P J t)))).trans hl
  rw [add_mul,one_mul,←hm]
  exact Nat.add_le_add hc₀ hi

end Directions.BandGap.Lift.Shelves
