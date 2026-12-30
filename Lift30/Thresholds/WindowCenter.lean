/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.WindowSlice

/-!
# Selecting the central third without losing the marked-pair information
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.SpanCount

open Wiring Wiring.Sectors Observers Rank.Projection
variable {P X A Y U V W : Finset ℂ} {x y z p q : ℂ}
  {B D i j t r s K H L M k u : ℕ} {e f : ℂ × ℂ} {G : Finset (ℂ × ℂ)}

structure Center (P : Finset ℂ) (i j r : ℕ) (G : Finset (ℂ × ℂ))
    (U V W : Finset ℂ) (α : ℝ) : Prop where
  teams : Team P i j U V
  left : U.card = r
  right : V.card = r
  inj : Set.InjOn (level α) ↑P
  span : Span P W α
  enclosed : W ⊆ hull P U V i j
  many : ∀ X : Finset ℂ, (∀ e ∈ G, ¬ (e.1 ∈ X ∧ e.2 ∈ X)) → r ≤ 2*(W \ X).card

theorem Group.select (h : Group P i j t G) (hp : Clean P) (hit : i ≤ t)
    (htj : t ≤ j) (hr : 3*r ≤ G.card) : ∃ U V W α, Center P i j r G U V W α := by
  let f : ℂ × ℂ → ℤ := fun e => place P t e.1
  have hi : Set.InjOn f ↑G := fun _ he _ hg heq =>
    h.fi hp he hg (order_inj hp t (h.pairs _ he).left (h.pairs _ hg).left heq)
  obtain ⟨L,hL,M,hM,R,hR,hl,hm,hr,h₁,h₂⟩ := thirds hi hr
  let U := L.image Prod.fst
  let V := R.image Prod.snd
  have hu : U.card = r :=
    (card_image_of_injOn ((h.fi hp).mono (coe_subset.mpr hL))).trans hl
  have hv : V.card = r :=
    (card_image_of_injOn ((h.si hp).mono (coe_subset.mpr hR))).trans hr
  have te : Team P i j U V := h.teams hL hR
  let W := Wiring.Sectors.inside P U V t
  obtain ⟨α,hα,hS⟩ := interval_span hp t U V
  refine ⟨U,V,W,α,te,hu,hv,hα,hS,interval_hull hp te.left te.right te.cross hit htj,?_⟩
  have mid (g) (hg : g ∈ M) : g.1 ∈ W ∧ g.2 ∈ W := by
    have he := h.pairs _ (hM hg)
    have hh := (he.start hp (h.time _ (hM hg))).1
    have left (x) (hx : x ∈ U) : place P t x < place P t g.1 := by
      obtain ⟨e,he,rfl⟩ := mem_image.mp hx
      exact h₁ _ he _ hg
    have right (y) (hy : y ∈ V) : place P t g.2 < place P t y := by
      obtain ⟨e,hye,rfl⟩ := mem_image.mp hy
      have he' := h.pairs _ (hR hye)
      exact (he.no_gap hp (h.time _ (hM hg)) he'.left (h₂ _ hg _ hye)).trans_lt
        (he'.start hp (h.time _ (hR hye))).1
    exact ⟨mem_filter.mpr ⟨he.left,left,fun _ hy => hh.trans (right _ hy)⟩,
      mem_filter.mpr ⟨he.right,fun _ hx => (left _ hx).trans hh,right⟩⟩
  intro X hx
  let F := M.filter fun e => e.1 ∈ X
  have hc : F.card ≤ (W \ X).card := by
    apply card_le_card_of_injOn Prod.snd _ ((h.si hp).mono
      (coe_subset.mpr ((filter_subset _ _).trans hM)))
    intro e he
    obtain ⟨he,hx'⟩ := mem_filter.mp he
    exact mem_sdiff.mpr ⟨(mid _ he).2,fun hg => hx _ (hM he) ⟨hx',hg⟩⟩
  have hd : (M.filter fun e => ¬ e.1 ∈ X).card ≤ (W \ X).card := by
    apply card_le_card_of_injOn Prod.fst _ ((h.fi hp).mono
      (coe_subset.mpr ((filter_subset _ _).trans hM)))
    intro e he
    obtain ⟨he,hx'⟩ := mem_filter.mp he
    exact mem_sdiff.mpr ⟨(mid _ he).1,hx'⟩
  have ht := card_filter_add_card_filter_not (s:=M) (fun e => e.1 ∈ X)
  unfold F at hc
  omega

end Directions.BandGap.Lift.SpanCount
