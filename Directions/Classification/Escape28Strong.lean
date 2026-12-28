module

public import Directions.Classification.Escape28Tail

/-!
# From many bounded-weight points to tightness of all local weights
-/

@[expose] public section
noncomputable section

open Finset Complex
open scoped Classical

namespace Directions.BandGap.Escape28
open Wiring.Sectors

variable {P T : Finset ℂ} {q t B r : ℝ} {a L U K b : ℕ} {x z : ℂ}

theorem Slack.margin (h : Slack P B a q) :
    a*(codes P).card + 3*P.card ≤ a*(2*P.card) := by
  have hp := inv_pos.mp (inverse_bounds h.two).1
  have hh := mul_le_mul_of_nonneg_left h.gap hp.le
  rw [← mul_assoc,mul_sub,← mul_assoc,mul_right_comm (a:ℝ),mul_inv_cancel₀ hp.ne',one_mul] at hh
  have hl : (a:ℝ)*(codes P).card + 3*P.card ≤ (a:ℝ)*(2*P.card) := by
    linarith [show 0 ≤ B^2*P.card by positivity,show 0 ≤ (P.card:ℝ) by positivity]
  exact_mod_cast hl

theorem Slack.cap (h : Slack P B a q) : (codes P).card ≤ 2*P.card := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < a from lt_of_lt_of_le (by decide) h.two)
  exact (Nat.le_add_right _ _).trans h.margin

theorem Slack.lines (h : Slack P B a q) : (lines P).card ≤ 2*P.card := by
  rw [card_lines]
  exact h.cap

theorem no_light (h : Size q t) (hg : General P) (hx : x ∈ weak P t a)
    (hz : z ∈ P \ weak P t L) (T : Finset ℂ) :
    (x,z) ∈ tail P T q t a L ∪ short P q := by
  have hp := (mem_filter.mp hx).1
  obtain ⟨hz,hn⟩ := mem_sdiff.mp hz
  rcases lt_or_ge q (dist x z) with he|he
  · have hxz := h.pos.trans he
    have hl : (x,z) ∈ long P q :=
      mem_long.mpr ⟨⟨hp,hz,dist_pos.mp hxz⟩,by rwa [dist_eq_norm] at he⟩
    refine mem_union_left _ (mem_inter.mpr ⟨mem_product.mpr ⟨hx,hz⟩,mem_sdiff.mpr ⟨hl,?_⟩⟩)
    intro h'
    obtain ⟨d,hd,hh⟩ := mem_biUnion.mp h'
    exact hn (h.both hg hh (mem_filter.mp hd).2).2
  exact mem_union_right _ (mem_filter.mpr ⟨mem_product.mpr ⟨hp,hz⟩,he⟩)

theorem strong_bound (h : Size q t) (hs : Slack P B a q)
    (hu : Sparse P q U) (h₁ : b*U ≤ P.card) (hw : P.card < a*(weak P t a).card)
    (h₂ : b*(tail P T q t a L).card ≤ 10*P.card^2) :
    b*(P \ weak P t L).card ≤ 11*a*P.card := by
  have hc : weak P t a ×ˢ (P \ weak P t L) ⊆ tail P T q t a L ∪ short P q := by
    rintro ⟨x,z⟩ he
    obtain ⟨hx,hz⟩ := mem_product.mp he
    exact no_light h hs.general hx hz T
  have ht := (card_le_card hc).trans (card_union_le ..)
  rw [card_product] at ht
  have he : b*((weak P t a).card*(P \ weak P t L).card) ≤ 11*P.card^2 := by
    linarith only [Nat.mul_le_mul_left b ht,h₂,Nat.mul_le_mul_left b hu.short,
      Nat.mul_le_mul_left P.card h₁]
  apply Nat.le_of_mul_le_mul_left _ hs.size
  linarith only [Nat.mul_le_mul_right (b*(P \ weak P t L).card) hw.le,Nat.mul_le_mul_left a he]

def closeSet (P : Finset ℂ) (r : ℝ) :=
  P.filter fun x => ∃ y ∈ P, x ≠ y ∧ ‖y-x‖ ≤ r

theorem tail_light (h : Size q t) (hx : x ∈ weak P t L) (hz : z ∈ P \ node P q x)
    (hn : (x,z) ∉ tail P T q t L K) :
    fan x z ∈ caps (codes P) (light P T q t K) t := by
  have hp := (mem_filter.mp hx).1
  obtain ⟨hz,hz'⟩ := mem_sdiff.mp hz
  have hh : q < dist x z := lt_of_not_ge fun he => hz' (mem_node.mpr ⟨hz,he⟩)
  have hl : (x,z) ∈ long P q := mem_long.mpr
    ⟨⟨hp,hz,dist_pos.mp (h.pos.trans hh)⟩,by rwa [dist_eq_norm] at hh⟩
  have hc : (x,z) ∈ (light P T q t K).biUnion (packet P q t) := by
    by_contra ha
    exact hn (mem_inter.mpr ⟨mem_product.mpr ⟨hx,hz⟩,mem_sdiff.mpr ⟨hl,ha⟩⟩)
  obtain ⟨d,hd,he⟩ := mem_biUnion.mp hc
  refine mem_biUnion.mpr ⟨d,hd,?_⟩
  rw [fan,code_sub_swap]
  exact (mem_edges.mp he).2

theorem close_weak_bound (h : Size q t) (hs : Slack P B a q)
    (hc : ¬ Chief P 2) (ht : T ⊆ codes P) (hu : Sparse P q U)
    (hab : a ≤ b) (h₁ : b*U ≤ P.card) (hr : r ≤ t^2)
    (h₂ : b*(tail P T q t L K).card ≤ 10*P.card^2) (hn : recordLimit b K ≤ P.card) :
    b*(closeSet P r ∩ weak P t L).card ≤ 11*a*P.card := by
  let A := closeSet P r ∩ weak P t L
  have ha : A ⊆ P := inter_subset_right.trans (filter_subset _ _)
  have hh : ∀ x ∈ A, ∃ y ∈ P, x ≠ y ∧ ‖y-x‖ ≤ t^2 := by
    intro x hx
    obtain ⟨y,hy,he,hxy⟩ := (mem_filter.mp (mem_inter.mp hx).1).2
    exact ⟨y,hy,he,hxy.trans hr⟩
  choose! s h₃ using hh
  have h₄ := all_rows hs.general h ha (fun _ hx => hu.ball hx) h₃
    (fun _ hx _ hz he => tail_light (T := T) (K := K) h (mem_inter.mp hx).2 hz he)
  have h₅ := records_size hs.general hs.size hs.lines hc (library_size ht hs.lines q t K) hn s
  have h₆ : a*((codes P).card+2*U)+P.card ≤ a*(2*P.card) := by
    linarith only [hs.margin,(Nat.mul_le_mul_right U hab).trans h₁]
  have h₇ : b*A.card ≤ 11*a*P.card := by
    apply Nat.le_of_mul_le_mul_left _ hs.size
    linarith only [Nat.mul_le_mul_left (a*b) h₄, Nat.mul_le_mul_left a h₅,
      Nat.mul_le_mul_left (b*A.card) h₆,Nat.mul_le_mul_left a h₂]
  exact h₇

end Directions.BandGap.Escape28
