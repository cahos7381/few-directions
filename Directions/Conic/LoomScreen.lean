module

public import Directions.Conic.LoomBroad

/-!
Any collection of crossings covered, in each fixed block, by pairs of
internally stationary teams of bounded total size is sparse in the
absence of a large conic.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.Wiring.Sectors

open Observers
variable {P A B X V U : Finset ℂ} {i j t k u p r s C D a b w q n : ℕ} {x y z : ℂ}
    {E : Finset (ℂ × ℂ)} {F : Finset (Finset ℂ × Finset ℂ)}

def guardCost (F : Finset (Finset ℂ × Finset ℂ)) :=
  ∑ f ∈ F, (f.1.card + f.2.card)

def Screen (P : Finset ℂ) (i j w : ℕ) (E : Finset (ℂ × ℂ)) :=
  ∃ F : Finset (Finset ℂ × Finset ℂ), guardCost F ≤ w*P.card ∧
    (∀ f ∈ F, f.1 ⊆ P ∧ f.2 ⊆ P ∧ still P f.1 i j ∧ still P f.2 i j) ∧
    ∀ e ∈ E, ∃ f ∈ F, e.1 ∈ f.1 ∧ e.2 ∈ f.2

def scene (P : Finset ℂ) (i j : ℕ) (A B : Finset ℂ) :=
  (active P i j).filter fun e => e.1 ∈ A ∧ e.2 ∈ B

theorem scene_card (P : Finset ℂ) (i j : ℕ) (A B : Finset ℂ) :
    (scene P i j A B).card ≤ ∑ x ∈ A, (B.filter (meeting P i j x)).card := by
  have hm : Set.MapsTo (Prod.fst : ℂ × ℂ → ℂ) ↑(scene P i j A B) ↑A :=
    fun _ h => (mem_filter.mp h).2.1
  rw [card_eq_sum_card_fiberwise hm]
  apply sum_le_sum
  intro x hx
  apply card_le_card_of_injOn Prod.snd
  · intro e he
    obtain ⟨he,hx⟩ := mem_filter.mp he
    obtain ⟨he,_,hb⟩ := mem_filter.mp he
    rw [←hx]
    exact mem_filter.mpr ⟨hb,(mem_active.mp he).2.2⟩
  intro e he f hf h
  exact Prod.ext ((mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm) h

theorem heavy_labels (hp : Regular P) (p r u i : ℕ) :
    ((active P i (i+blockRate p*r)).filter
      fun e => ¬light P p u i (i+blockRate p*r) r e.1).card ≤
      blockRate p*(labels P p u i (i+blockRate p*r)).card := by
  let j := i+blockRate p*r
  let H := P.filter fun x => ¬light P p u i j r x
  have hs : ((active P i j).filter fun e => ¬light P p u i j r e.1) ⊆ scene P i j H P := by
    intro e he
    obtain ⟨he,hl⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨he,mem_filter.mpr ⟨(mem_active.mp he).1,hl⟩,(mem_active.mp he).2.1⟩
  have hh (x) (hx : x ∈ H) :
      (P.filter (meeting P i j x)).card ≤ blockRate p*debit P p u i j x := by
    obtain ⟨hx,hl⟩ := mem_filter.mp hx
    have hb := row_le (i:=i) (j:=i+blockRate p*r) hp (Subset.refl P) hx
    rw [Nat.add_sub_cancel_left] at hb
    exact hb.trans (Nat.mul_le_mul_left _ (le_of_not_gt hl))
  apply ((card_le_card hs).trans (scene_card ..)).trans
  apply (sum_le_sum hh).trans
  rw [← mul_sum]
  apply Nat.mul_le_mul_left
  unfold debit
  rw [sum_card_fiberwise_eq_card_filter]
  exact card_filter_le _ _

theorem screen_count (hp : Regular P) (h : Broad p r s C u)
    (he : E ⊆ active P i (i+blockRate p*r)) (hs : Screen P i (i+blockRate p*r) w E) :
    E.card ≤ w*P.card*(16*p*r) + blockRate p*(labels P p u i (i+blockRate p*r)).card := by
  let j := i+blockRate p*r
  obtain ⟨F,hf,hU,hc⟩ := hs
  let L (f : Finset ℂ × Finset ℂ) := f.1.filter (light P p u i j r)
  let T (f : Finset ℂ × Finset ℂ) := scene P i j (L f) f.2
  let H := (active P i j).filter fun e => ¬light P p u i j r e.1
  have hsub : E ⊆ (F.biUnion T) ∪ H := by
    intro e hx
    by_cases hl : light P p u i j r e.1
    · obtain ⟨f,hf₀,ha,hb⟩ := hc e hx
      exact mem_union_left _ (mem_biUnion.mpr
        ⟨f,hf₀,mem_filter.mpr ⟨he hx,mem_filter.mpr ⟨ha,hl⟩,hb⟩⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨he hx,hl⟩)
  have htile (f) (hg : f ∈ F) : (T f).card ≤ (f.1.card+f.2.card)*(16*p*r) := by
    obtain ⟨ha,hb,sa,sb⟩ := hU _ hg
    have hl : L f ⊆ f.1 := filter_subset ..
    apply (scene_card ..).trans
    apply (light_count hp h (hl.trans ha) hb (sa.mono hl) sb
      (fun _ hx => (mem_filter.mp hx).2)).trans
    exact Nat.mul_le_mul (Nat.add_le_add_right (card_le_card hl) _) (Nat.sub_le _ _)
  apply ((card_le_card hsub).trans (card_union_le ..)).trans
  apply Nat.add_le_add _ (heavy_labels hp p r u i)
  apply (card_biUnion_le.trans (sum_le_sum htile)).trans
  rw [← sum_mul]
  exact Nat.mul_le_mul_right _ hf

theorem shrink_screen (h : Screen P i j w E) {E' : Finset (ℂ × ℂ)} (hs : E' ⊆ E) :
    Screen P i j w E' := by
  obtain ⟨F,hf,g,h⟩ := h
  exact ⟨F,hf,g,fun _ hx => h _ (hs hx)⟩

def slice (P : Finset ℂ) (E : Finset (ℂ × ℂ)) (L b : ℕ) :=
  E ∩ active P (b*L) ((b+1)*L)

theorem slice_count (hp : Regular P) (he : E ⊆ pairs P)
    (hd : (lines P).card ≤ a*b) (hb : 0 < b) :
    E.card ≤ ∑ i ∈ range a, (slice P E b i).card := by
  have hs : (slopeSet P).card ≤ (lines P).card := by
    rw [card_lines]
    exact card_image_le
  have hu : E ⊆ (range a).biUnion (slice P E b) := by
    intro e hx
    obtain ⟨hm,hl⟩ := mem_filter.mp (he hx)
    obtain ⟨h₁,h₂⟩ := mem_product.mp hm
    let t := tick P e.1 e.2
    have ht : t < a*b := (hp.tick_lt h₁ h₂ (ne_of_apply_ne _ hl.ne)).trans_le (hs.trans hd)
    refine mem_biUnion.mpr ⟨t/b,mem_range.mpr ((Nat.div_lt_iff_lt_mul hb).mpr ht),
      mem_inter.mpr ⟨hx,mem_filter.mpr ⟨he hx,Nat.div_mul_le_self _ _,?_⟩⟩⟩
    exact (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self _)
  exact (card_le_card hu).trans card_biUnion_le

theorem screen_sum (hp : Regular P) (h : Broad p r s C u) (he : E ⊆ pairs P)
    (hd : (lines P).card ≤ a*(blockRate p*r))
    (hs : ∀ b, Screen P (b*(blockRate p*r)) ((b+1)*(blockRate p*r)) w
      (slice P E (blockRate p*r) b)) :
    E.card ≤ a*(w*P.card*(16*p*r)) + blockRate p*(tagged P (pen p) u).card := by
  have hb (b) (_ : b ∈ range a) :
      (slice P E (blockRate p*r) b).card ≤ w*P.card*(16*p*r) +
        blockRate p*(labels P p u (b*(blockRate p*r)) ((b+1)*(blockRate p*r))).card := by
    have hm := hs b
    unfold slice at hm ⊢
    rw [Nat.add_mul,one_mul] at hm ⊢
    exact screen_count hp h inter_subset_right hm
  have ht := sum_le_sum hb
  rw [sum_add_distrib,sum_const_nat (m:=w*P.card*(16*p*r)) (fun _ _ => rfl),
    card_range,← mul_sum] at ht
  exact ((slice_count hp he hd (Nat.mul_pos h.pos.2.2.1 h.pos.2.1)).trans ht).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (label_sum P p u _ _)) _)

theorem coverage_price (hp : 0 < p) (hr : 0 < r)
    (hn : blockRate p*r ≤ n) (hw : 2*(D+1)*q*w ≤ p) :
    ∃ a, D*n ≤ a*(blockRate p*r) ∧ 2*q*(a*(w*n*(16*p*r))) ≤ n^2 := by
  let a := D*n/(blockRate p*r)+1
  have hd : 0 < blockRate p*r := by unfold blockRate;positivity
  have ha : D*n < a*(blockRate p*r) :=
    (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
  have he : a*(blockRate p*r) ≤ (D+1)*n := by
    unfold a
    rw [add_mul,one_mul]
    exact (Nat.add_le_add (Nat.div_mul_le_self _ _) hn).trans_eq (by ring)
  refine ⟨a,ha.le,?_⟩
  apply Nat.le_of_mul_le_mul_left _ hp
  unfold blockRate at he
  linarith only [Nat.mul_le_mul_left (2*q*w*n) he,Nat.mul_le_mul_right (n^2) hw]

theorem screen_gain (hp : Regular P) (h : Broad p r s C u)
    (hu : 0 < u) (hw : 2*(D+1)*q*w ≤ p) (hq : 4*(2*q*blockRate p)*toll (pen p) ≤ u)
    (hn : blockRate p*r ≤ P.card) (hm : (lines P).card ≤ D*P.card)
    (he : E ⊆ pairs P) (he' : P.card^2 ≤ q*E.card)
    (hs : ∀ b, Screen P (b*(blockRate p*r)) ((b+1)*(blockRate p*r)) w
      (slice P E (blockRate p*r) b)) :
    ∃ X, Full P X ∧ P.card < 4*(2*q*blockRate p)*X.card := by
  have hp₀ := h.rate
  have hr := h.pos.2.1
  have hn' := (Nat.mul_pos h.pos.2.2.1 hr).trans_le hn
  obtain ⟨a,ha,ha'⟩ := coverage_price hp₀ hr hn hw
  have h₀ := screen_sum hp h he (hm.trans ha) hs
  apply score_gain hp hn' h.pos.2.2.2 hu hq
  linarith only [Nat.mul_le_mul_left (2*q) h₀,ha',he']
end Directions.Wiring.Sectors
