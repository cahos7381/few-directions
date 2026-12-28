module

public import Directions.Conic.LoomOpen

/-!
Any collection of crossings covered, in each fixed block, by pairs of
teams with at least one internally stationary team per pair of bounded total size is sparse in the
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

def OneScreen (P : Finset ℂ) (i j w : ℕ) (E : Finset (ℂ × ℂ)) :=
  ∃ F : Finset (Finset ℂ × Finset ℂ), guardCost F ≤ w*P.card ∧
    (∀ f ∈ F, f.1 ⊆ P ∧ f.2 ⊆ P ∧ (still P f.1 i j ∨ still P f.2 i j)) ∧
    ∀ e ∈ E, ∃ f ∈ F, e.1 ∈ f.1 ∧ e.2 ∈ f.2


theorem one_screen_count (hp : Regular P) (h : OpenBlock p r s C u)
    (he : E ⊆ active P i (i+blockRate p*r)) (hs : OneScreen P i (i+blockRate p*r) w E) :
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
    obtain ⟨ha,hb,hs⟩ := hU _ hg
    have hl : L f ⊆ f.1 := filter_subset ..
    apply (scene_card ..).trans
    apply (light_open_count hp h (hl.trans ha) hb (hs.imp (fun h => h.mono hl) id)
      (fun _ hx => (mem_filter.mp hx).2)).trans
    exact Nat.mul_le_mul (Nat.add_le_add_right (card_le_card hl) _) (Nat.sub_le _ _)
  apply ((card_le_card hsub).trans (card_union_le ..)).trans
  apply Nat.add_le_add _ (heavy_labels hp p r u i)
  apply (card_biUnion_le.trans (sum_le_sum htile)).trans
  rw [← sum_mul]
  exact Nat.mul_le_mul_right _ hf


theorem one_screen_sum (hp : Regular P) (h : OpenBlock p r s C u) (he : E ⊆ pairs P)
    (hd : (lines P).card ≤ a*(blockRate p*r))
    (hs : ∀ b, OneScreen P (b*(blockRate p*r)) ((b+1)*(blockRate p*r)) w
      (slice P E (blockRate p*r) b)) :
    E.card ≤ a*(w*P.card*(16*p*r)) + blockRate p*(tagged P (pen p) u).card := by
  have hb (b) (_ : b ∈ range a) :
      (slice P E (blockRate p*r) b).card ≤ w*P.card*(16*p*r) +
        blockRate p*(labels P p u (b*(blockRate p*r)) ((b+1)*(blockRate p*r))).card := by
    have hm := hs b
    unfold slice at hm ⊢
    rw [Nat.add_mul,one_mul] at hm ⊢
    exact one_screen_count hp h inter_subset_right hm
  have ht := sum_le_sum hb
  rw [sum_add_distrib,sum_const_nat (m:=w*P.card*(16*p*r)) (fun _ _ => rfl),
    card_range,← mul_sum] at ht
  exact ((slice_count hp he hd (Nat.mul_pos h.broad.pos.2.2.1 h.broad.pos.2.1)).trans ht).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (label_sum P p u _ _)) _)

theorem one_screen_gain (hp : Regular P) (h : OpenBlock p r s C u)
    (hu : 0 < u) (hw : 2*(D+1)*q*w ≤ p) (hq : 4*(2*q*blockRate p)*toll (pen p) ≤ u)
    (hn : blockRate p*r ≤ P.card) (hm : (lines P).card ≤ D*P.card)
    (he : E ⊆ pairs P) (he' : P.card^2 ≤ q*E.card)
    (hs : ∀ b, OneScreen P (b*(blockRate p*r)) ((b+1)*(blockRate p*r)) w
      (slice P E (blockRate p*r) b)) :
    ∃ X, Full P X ∧ P.card < 4*(2*q*blockRate p)*X.card := by
  have hp₀ := h.broad.rate
  have hr := h.broad.pos.2.1
  have hn' := (Nat.mul_pos h.broad.pos.2.2.1 hr).trans_le hn
  obtain ⟨a,ha,ha'⟩ := coverage_price hp₀ hr hn hw
  have h₀ := one_screen_sum hp h he (hm.trans ha) hs
  apply score_gain hp hn' h.broad.pos.2.2.2 hu hq
  linarith only [Nat.mul_le_mul_left (2*q) h₀,ha',he']

def OneEnclosed (P : Finset ℂ) (E : Finset (ℂ × ℂ)) (L w : ℕ) :=
  ∀ b, OneScreen P (b*L) ((b+1)*L) w (slice P E L b)

theorem one_sparse (hd : 2 ≤ D) (hq : 0 < q) (w : ℕ) :
    ∃ L N : ℕ, 0 < L ∧ ∀ P : Finset ℂ, Regular P → N ≤ P.card →
      (lines P).card ≤ D*P.card → ¬Chief P D →
      ∀ E ⊆ pairs P, OneEnclosed P E L w → q*E.card < P.card^2 := by
  let p := 2*(D+1)*q*w+1
  have hp : 0 < p := Nat.succ_pos _
  let a := 2*q*blockRate p
  have ha : 0 < a := by unfold a blockRate;positivity
  let u := 4*a*toll (pen p)+1
  obtain ⟨r,s,C,h⟩ := make_open_block hp u
  let L := blockRate p*r
  let N := 10^27*a^11*D^5 + 9000000*D^7 + L
  refine ⟨L,N,Nat.mul_pos h.broad.pos.2.2.1 h.broad.pos.2.1,?_⟩
  intro P hP hn hm hne E he hs
  obtain ⟨h₀,h₁,h₂⟩ := Fixed.unpack (a:=10^27*a^11*D^5) (b:=9000000*D^7) (c:=L) hn
  by_contra! hh
  exact hne (force_chief hP ha hd h₂ h₁ hm (one_screen_gain hP h (Nat.succ_pos _)
    (show 2*(D+1)*q*w ≤ p from Nat.le_succ _) (Nat.le_succ _)
    h₀ hm he hh hs))


end Directions.Wiring.Sectors
