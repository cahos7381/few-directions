module

public import Directions.Conic.LoomArc

/-!
A complete rectangle needs an internally stationary order on only one
of its two teams. The first conic may then be used as the target team
for subsequent external observations on both sides.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.Wiring.Sectors

open Observers Views.Spread
variable {P A B X V U T W : Finset ℂ} {i j t k u p r s C D : ℕ} {x y z : ℂ}
    {d : Bool} {E : Finset (ℂ × ℂ)}

structure OpenBlock (p r s C u : ℕ) : Prop where
  broad : Broad p r s C u
  arc : ArcEnough C s
  ratio : factor (blockRate p) * (7*s) ≤ 2*r

theorem make_open_block (hp : 0 < p) (u : ℕ) :
    ∃ r s C, OpenBlock p r s C u := by
  let D := blockRate p
  let H := 2^20+4*factor D
  let C := D*H
  have ha : 2^20 ≤ H := Nat.le_add_right _ _
  have hb : 4*factor D ≤ H := Nat.le_add_left _ _
  obtain ⟨s,_,h₀,h₁,h₂,h₃,h₄⟩ :=
    Fixed.supply (linearLimit 6 4 (budget D))
      (linearLimit 6 4 (budget C)+linearLimit 6 4 (budget (256*C)))
      (factor C*5+factor (256*C)*5+512) (2*pen p*u)
  let r := H*s
  have hg : s ≤ r := Nat.le_mul_of_pos_left _ (show 0 < H by omega)
  have h₅ : 2^20*s ≤ r := Nat.mul_le_mul_right _ ha
  have hw : Widths D r C s := by
    refine ⟨by omega,⟨by omega,by omega⟩,?_,?_,by omega⟩
    · unfold C r;rw [Nat.mul_assoc]
    unfold r
    linarith only [Nat.mul_le_mul_right s hb,Nat.zero_le (factor D*s)]
  refine ⟨r,s,C,⟨hp,hw,h₅,h₄.trans hg⟩,
    ⟨by unfold C D H blockRate;positivity,by omega,by omega,by omega⟩,?_⟩
  change factor D * (7*s) ≤ 2*(H*s)
  linarith only [Nat.mul_le_mul_right s hb,Nat.zero_le (factor D*s)]

namespace OpenBlock
variable (h : OpenBlock p r s C u)
include h

theorem seed (hp : Regular P) (ha : A ⊆ P) (hb : B ⊆ P)
    (hs : still P B i (i+blockRate p*r))
    (hc : ∀ x ∈ A, ∀ y ∈ B, faced P i (i+blockRate p*r) d x y)
    (hna : 3*r ≤ A.card) (hnb : 3*r ≤ B.card) :
    ∃ X, Full P X ∧ 7*s ≤ (A ∩ X).card ∧ 7*s ≤ (B ∩ X).card := by
  obtain ⟨X,hX,_,hsize⟩ :=
    gain_full hp ha hb hs (d:=d) hc hna hnb h.broad.widths.first h.ratio
  rw [h.broad.widths.shrink] at hc
  have h₁ := off_arc hp hX ha (B:=B ∩ X) inter_subset_right (d:=d)
    (fun x hx y hy => hc x hx y (mem_inter.mp hy).1) hsize h.arc
  have := card_sdiff_add_card_inter A X
  have := h.broad.room
  exact ⟨X,hX,by omega,hsize⟩

theorem whole (hp : Regular P) (h₀ : Packet P A B i (i+blockRate p*r))
    (hs : still P A i (i+blockRate p*r) ∨ still P B i (i+blockRate p*r))
    (hna : 3*r ≤ A.card) (hnb : 3*r ≤ B.card) :
    ∃ X, Full P X ∧ (hull P A B i (i+blockRate p*r) \ X).card ≤ 6*s := by
  have hh : ∃ X, Full P X ∧ 7*s ≤ (A ∩ X).card ∧ 7*s ≤ (B ∩ X).card := by
    rcases hs with hs|hs
    · obtain ⟨X,hX,h₁,h₂⟩ := h.seed hp h₀.right h₀.left hs (d:=false)
        (fun _ hx _ hy => h₀.meet _ hy _ hx) hnb hna
      exact ⟨X,hX,h₂,h₁⟩
    exact h.seed hp h₀.left h₀.right hs (d:=true) h₀.meet hna hnb
  obtain ⟨X,hX,hA,hB⟩ := hh
  rw [h.broad.widths.shrink]
  let U := ahead P B i (i+C*s)
  let V := behind P A i (i+C*s)
  have h₁ : (U \ X).card < 3*s := off_arc hp hX (filter_subset ..)
    (B:=B ∩ X) inter_subset_right (d:=true)
    (fun _ hx _ hy => (mem_filter.mp hx).2 _ (mem_inter.mp hy).1) hB h.arc
  have h₂ : (V \ X).card < 3*s := off_arc hp hX (filter_subset ..)
    (B:=A ∩ X) inter_subset_right (d:=false)
    (fun _ hx _ hy => (mem_filter.mp hx).2 _ (mem_inter.mp hy).1) hA h.arc
  refine ⟨X,hX,?_⟩
  have he : hull P A B i (i+C*s) \ X = U \ X ∪ V \ X := by
    change (U ∪ V) \ X = _
    ext
    simp
    tauto
  rw [he]
  exact (card_union_le ..).trans (by omega)

theorem contains (hp : Regular P)
    (h₀ : Packet P A B i (i+blockRate p*r))
    (hs : still P A i (i+blockRate p*r) ∨ still P B i (i+blockRate p*r))
    (hna : 16*p*r ≤ A.card) (hnb : 16*p*r ≤ B.card) :
    ∃ X ∈ bright P (pen p) u, (A ∩ marks P X (pen p)).Nonempty ∧
      r ≤ (B ∩ marks P X (pen p)).card := by
  have hr := h.broad.pos.2.1
  have hp₀ := h.broad.rate
  have hm : 0 < 16*p*r := by positivity
  obtain ⟨t,hit,htj,hh⟩ := synced h₀.meet (Nat.mul_pos (hm.trans_le hna) (hm.trans_le hnb))
  rw [Nat.add_sub_cancel_left] at hh
  obtain ⟨U,hU,V,hV,hu,hv,W,α,hα,hS,hw,hw₁,hw₂⟩ :=
    h₀.extraction hp hit htj.le (h.broad.rich_time hna hnb hh)
  have hu' := hU.trans h₀.left
  have hv' := hV.trans h₀.right
  obtain ⟨X,hX,hE⟩ := h.whole hp
    ⟨hu',hv',fun _ hx _ hy => h₀.meet _ (hU hx) _ (hV hy)⟩
    (hs.imp (fun h => h.mono hU) (fun h => h.mono hV)) hu.ge hv.ge
  have hn := (card_le_card hw).trans (hull_size hp hu' hv'
    (card_pos.mp (by omega)) (card_pos.mp (by omega)) _ _)
  rw [Nat.add_sub_cancel_left] at hn
  have he := (card_le_card (sdiff_subset_sdiff hw (Subset.refl _))).trans hE
  have hc := h.broad.space hp hX hα hS hn he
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
  exact ⟨X,bright_of_marks hX h.broad.pos.2.2.2
    (h.broad.take.trans (hl.trans (card_le_card inter_subset_right))),
    card_pos.mp (hr.trans_le (large A hw₁)),hl⟩
end OpenBlock

theorem row_flip (A B : Finset ℂ) (R : ℂ → ℂ → Prop) :
    (∑ a ∈ A, (B.filter (R a)).card) =
      ∑ b ∈ B, (A.filter fun a => R a b).card := by
  simp_rw [card_filter]
  exact sum_comm

theorem one_rectangle (hp : Regular P) (hu : U ⊆ P) (hv : V ⊆ P)
    (hij : i ≤ j) (hs : still P U i j ∨ still P V i j) (hr : 0 < r)
    (hd : (U.card+V.card)*(r-1) <
      ∑ a ∈ U, (V.filter (meeting P i j a)).card) :
    ∃ X ⊆ U, ∃ Y ⊆ V, r ≤ X.card ∧ r ≤ Y.card ∧
      (∀ x ∈ X, ∀ y ∈ Y, meeting P i j x y) := by
  rcases hs with su|sv
  · have hrow : ∀ a ∈ V, ∀ b ∈ U, ∀ c ∈ U, ∀ d ∈ U,
        place P i b ≤ place P i c → place P i c ≤ place P i d →
        meeting P i j b a → meeting P i j d a → meeting P i j c a := by
      intro a ha b hb c hc d hD hbc hcd hab had
      rw [meeting_iff hp (hu hb) (hv ha) hij] at hab
      rw [meeting_iff hp (hu hD) (hv ha) hij] at had
      rw [meeting_iff hp (hu hc) (hv ha) hij]
      exact ⟨lt_of_le_of_lt hcd had.1,hab.2.trans_le (still_le hp hu hij su hb hc hbc)⟩
    rw [row_flip U V (meeting P i j),add_comm U.card] at hd
    obtain ⟨Y,hY,X,hX,hy,hx,hxy,_⟩ :=
      row_rectangle (fun a b => meeting P i j b a) (place P i) hrow hr hd
    exact ⟨X,hX,Y,hY,hx,hy,fun _ hx _ hy => hxy _ hy _ hx⟩
  have hrow : ∀ a ∈ U, ∀ b ∈ V, ∀ c ∈ V, ∀ d ∈ V,
      place P i b ≤ place P i c → place P i c ≤ place P i d →
      meeting P i j a b → meeting P i j a d → meeting P i j a c := by
    intro a ha b hb c hc d hD hbc hcd hab had
    rw [meeting_iff hp (hu ha) (hv hb) hij] at hab
    rw [meeting_iff hp (hu ha) (hv hD) hij] at had
    rw [meeting_iff hp (hu ha) (hv hc) hij]
    exact ⟨hab.1.trans_le hbc,lt_of_le_of_lt (still_le hp hv hij sv hc hD hcd) had.2⟩
  obtain ⟨X,hX,Y,hY,hx,hy,hxy,_⟩ := row_rectangle (meeting P i j) (place P i) hrow hr hd
  exact ⟨X,hX,Y,hY,hx,hy,hxy⟩

theorem light_open_count (hp : Regular P) (h : OpenBlock p r s C u)
    (ha : A ⊆ P) (hb : B ⊆ P)
    (hs : still P A i (i+blockRate p*r) ∨ still P B i (i+blockRate p*r))
    (hl : ∀ x ∈ A, light P p u i (i+blockRate p*r) r x) :
    (∑ a ∈ A, (B.filter (meeting P i (i+blockRate p*r) a)).card) ≤
      (A.card+B.card)*(16*p*r-1) := by
  by_contra! hd
  obtain ⟨U,hU,V,hV,hU',hV',hc⟩ :=
    one_rectangle hp ha hb (by omega) hs
      (show 0 < 16*p*r by have := h.broad.rate;have := h.broad.pos.2.1;positivity) hd
  have hh : Packet P U V i (i+blockRate p*r) := ⟨hU.trans ha,hV.trans hb,hc⟩
  obtain ⟨X,hX,⟨x,hx⟩,hv⟩ := h.contains hp hh (hs.imp (fun ha => ha.mono hU) (fun hb => hb.mono hV)) hU' hV'
  obtain ⟨hu,hx⟩ := mem_inter.mp hx
  exact (not_le.mpr (hl x (hU hu))) (hv.trans (labels_pay hX hx (hc _ hu)))



end Directions.Wiring.Sectors
