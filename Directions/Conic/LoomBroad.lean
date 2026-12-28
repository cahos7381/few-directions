module

public import Directions.Conic.LoomInside

/-!
If internally ordered teams cross one another in a dense subgraph,
the conic marks pay for most crossings. The aspect ratio remains free.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.Wiring.Sectors

open Observers Views.Spread
variable {P A B X V U T W : Finset ℂ} {i j t k u p r s C D : ℕ} {x y z : ℂ}

def blockRate (p : ℕ) := 16*p^2
def pen (p : ℕ) := 5024*(16*blockRate p)

structure Broad (p r s C u : ℕ) : Prop where
  rate : 0 < p
  widths : Widths (blockRate p) r C s
  room : 2^20*s ≤ r
  take : 2*pen p*u ≤ r

namespace Broad
variable (h : Broad p r s C u)
include h

theorem pos : 0 < s ∧ 0 < r ∧ 0 < blockRate p ∧ 0 < pen p := by
  have := h.widths.second.obs
  have := h.widths.first
  have := h.rate
  exact ⟨by omega,by omega,by unfold blockRate;positivity,by unfold pen blockRate;positivity⟩

theorem space (hp : Regular P) (hf : Full P X) {α : ℝ}
    (hi : Set.InjOn (level α) ↑P) (hs : Span P W α)
    (hn : W.card ≤ 2*(blockRate p*r)) (he : (W \ X).card ≤ 6*s) :
    (W \ marks P X (pen p)).card ≤ r := by
  have hd := h.pos.2.2.1
  have h₀ := h.pos.1
  have hm := unmarked_span hp hf (show 0 < 16*blockRate p by positivity) hi hs
  have hu : 10051*(W \ X).card+10050 ≤ 2^17*s := by omega
  have hv : 2^17*s ≤ r/2 := by
    have := h.room
    omega
  unfold pen
  apply Nat.le_of_mul_le_mul_left _ hd
  linarith only [hm,hn,Nat.mul_le_mul_left (blockRate p) hu,
    Nat.mul_le_mul_left (blockRate p) (show 2*(2^17*s) ≤ r by omega),
    Nat.zero_le (blockRate p*r)]

theorem rich_time {a b c : ℕ} (ha : 16*p*r ≤ a) (hb : 16*p*r ≤ b)
    (hc : a*b ≤ blockRate p*r*c) : 3*(3*r) ≤ c := by
  have hd := Nat.mul_pos h.pos.2.2.1 h.pos.2.1
  apply Nat.le_of_mul_le_mul_left _ hd
  unfold blockRate at hc ⊢
  linarith only [Nat.mul_le_mul ha hb,hc,Nat.zero_le (p^2*r^2)]

theorem contains (hp : Regular P)
    (h₀ : Packet P A B i (i+blockRate p*r))
    (ha : still P A i (i+blockRate p*r)) (hb : still P B i (i+blockRate p*r))
    (hna : 16*p*r ≤ A.card) (hnb : 16*p*r ≤ B.card) :
    ∃ X ∈ bright P (pen p) u, (A ∩ marks P X (pen p)).Nonempty ∧
      r ≤ (B ∩ marks P X (pen p)).card := by
  have hr := h.pos.2.1
  have hp₀ := h.rate
  have hm : 0 < 16*p*r := by positivity
  obtain ⟨t,hit,htj,hh⟩ := synced h₀.meet (Nat.mul_pos (hm.trans_le hna) (hm.trans_le hnb))
  rw [Nat.add_sub_cancel_left] at hh
  obtain ⟨U,hU,V,hV,hu,hv,W,α,hα,hS,hw,hw₁,hw₂⟩ :=
    h₀.extraction hp hit htj.le (h.rich_time hna hnb hh)
  have hu' := hU.trans h₀.left
  have hv' := hV.trans h₀.right
  obtain ⟨X,hX,hE⟩ := whole_rectangle hp hu' hv' (ha.mono hU) (hb.mono hV)
    (fun _ hx _ hy => h₀.meet _ (hU hx) _ (hV hy)) hu.ge hv.ge h.widths
  have hn := (card_le_card hw).trans (hull_size hp hu' hv'
    (card_pos.mp (by omega)) (card_pos.mp (by omega)) _ _)
  rw [Nat.add_sub_cancel_left] at hn
  have he := (card_le_card (sdiff_subset_sdiff hw (Subset.refl _))).trans hE
  have hc := h.space hp hX hα hS hn he
  have large (T : Finset ℂ) (ht : 3*r ≤ (W ∩ T).card) :
      r ≤ (T ∩ marks P X (pen p)).card := by
    have h₁ : W ∩ T ⊆ (W \ marks P X (pen p)) ∪ (T ∩ marks P X (pen p)) := by
      intro x hx
      obtain ⟨hx,hx'⟩ := mem_inter.mp hx
      by_cases ht : x ∈ marks P X (pen p)
      · exact mem_union_right _ (mem_inter.mpr ⟨hx',ht⟩)
      exact mem_union_left _ (mem_sdiff.mpr ⟨hx,ht⟩)
    have := (ht.trans (card_le_card h₁)).trans (card_union_le ..)
    omega
  have hl := large B hw₂
  exact ⟨X,bright_of_marks hX h.pos.2.2.2
    (h.take.trans (hl.trans (card_le_card inter_subset_right))),
    card_pos.mp (hr.trans_le (large A hw₁)),hl⟩
end Broad

def labels (P : Finset ℂ) (p u i j : ℕ) :=
  (tagged P (pen p) u).filter fun e => i ≤ tick P e.1 e.2 ∧ tick P e.1 e.2 < j

def debit (P : Finset ℂ) (p u i j : ℕ) (x : ℂ) :=
  ((labels P p u i j).filter fun z => z.1 = x).card

theorem labels_pay (hX : X ∈ bright P (pen p) u) (hx : x ∈ marks P X (pen p))
    (hc : ∀ y ∈ B, meeting P i j x y) :
    (B ∩ marks P X (pen p)).card ≤ debit P p u i j x := by
  apply card_le_card_of_injOn (fun y => (x,y))
  · intro y hy
    obtain ⟨hb,hy⟩ := mem_inter.mp hy
    have hh : (x,y) ∈ tagged P (pen p) u :=
      mem_biUnion.mpr ⟨X,hX,mem_product.mpr ⟨hx,hy⟩⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hh,(hc _ hb).2⟩,rfl⟩
  exact fun _ _ _ _ h => (Prod.mk.inj h).2

def light (P : Finset ℂ) (p u i j r : ℕ) (x : ℂ) :=
  debit P p u i j x < r

theorem light_count (hp : Regular P) (h : Broad p r s C u)
    (ha : A ⊆ P) (hb : B ⊆ P)
    (sa : still P A i (i+blockRate p*r)) (sb : still P B i (i+blockRate p*r))
    (hl : ∀ x ∈ A, light P p u i (i+blockRate p*r) r x) :
    (∑ a ∈ A, (B.filter (meeting P i (i+blockRate p*r) a)).card) ≤
      (A.card+B.card)*(16*p*r-1) := by
  by_contra! hd
  obtain ⟨U,hU,V,hV,hU',hV',hc,_,_⟩ :=
    meeting_rectangle hp ha hb (by omega) sa sb
      (show 0 < 16*p*r by have := h.rate;have := h.pos.2.1;positivity) hd
  have hh : Packet P U V i (i+blockRate p*r) := ⟨hU.trans ha,hV.trans hb,hc⟩
  obtain ⟨X,hX,⟨x,hx⟩,hv⟩ := h.contains hp hh (sa.mono hU) (sb.mono hV) hU' hV'
  obtain ⟨hu,hx⟩ := mem_inter.mp hx
  exact (not_le.mpr (hl x (hU hu))) (hv.trans (labels_pay hX hx (hc _ hu)))

theorem label_sum (P : Finset ℂ) (p u L M : ℕ) :
    (∑ b ∈ range M, (labels P p u (b*L) ((b+1)*L)).card) ≤ (tagged P (pen p) u).card := by
  let t (a : ℂ × ℂ) := tick P a.1 a.2 / L
  calc
    _ ≤ ∑ b ∈ range M, ((tagged P (pen p) u).filter fun a => t a = b).card := by
      apply sum_le_sum
      intro b _
      apply card_le_card
      intro a ha
      obtain ⟨h,h₁,h₂⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨h,Nat.div_eq_of_lt_le h₁ h₂⟩
    _ ≤ _ := by
      rw [sum_card_fiberwise_eq_card_filter]
      exact card_filter_le _ _
end Directions.Wiring.Sectors
