/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.DuoWords

/-!
# Discarding the rare failures of the three-ray dictionary
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average

namespace Flow
variable {Ω : Type*}

open Bands _root_.Directions.BandGap.Lift.Duo

variable {P : Flow Ω} {ω : Ω} {N R J T H q C : ℕ} {Q D : ℤ → ℂ} {G : Set ℂ}
  {x y u v : ℤ} {X Y I : Finset ℤ} {E : Finset (ℤ × ℤ)} {A : Finset ℝ}


theorem glitches_small (hd : P.Travelling ω) (hs : P.Single ω) (he : P.Separated ω)
    (ha : ∀ i, P.speed ω i ∈ A) (q : ℕ) :
    ∀ᶠ R : ℕ in atTop, ∃ H : ℕ, ∀ᶠ n : ℕ in atTop, ∀ N ≤ n,
      q*(P.glitches ω N n R H).card < n^2 := by
  filter_upwards [eventually_gt_atTop (2*q*3*A.card*7*3)] with R hr
  obtain ⟨H,_,hH⟩ := few_faults (hd.between_rows hs he) hs.agree A R 1 0 (2*q)
  refine ⟨H, ?_⟩
  filter_upwards [hH,eventually_ge_atTop R] with n hn hr'
  simp only [one_mul,Nat.add_zero] at hn
  intro N hN
  have hr₀ : 0 < R := Nat.zero_lt_of_lt hr
  have hn₀ := hr₀.trans_le hr'
  let L := P.lonely ω A N R 3
  let F := faultsIn (P.speed ω) (P.contact ω) A n R n H
  have hb : P.glitches ω N n R H ⊆ (L ×ˢ Tail.axis N) ∪ F := by
    rintro ⟨x,y⟩ hp
    obtain ⟨hxy,hb⟩ := mem_filter.mp hp
    obtain ⟨hm,hv,ht⟩ := mem_filter.mp hxy
    obtain ⟨hx,hy⟩ := mem_product.mp hm
    by_cases hc : 3 ≤ (P.satellites ω N R x).card
    · have hi : Tail.axis N ⊆ Tail.axis n := Icc_subset_Icc (by omega) (by omega)
      exact mem_union_right _ (faultsIn_mem (hi hx) (hi hy) (ha x) (ha y)
        hv ht fun hh => hb ⟨hc,hh⟩)
    exact mem_union_left _ (mem_product.mpr ⟨mem_filter.mpr ⟨hx,ha _,lt_of_not_ge hc⟩,hy⟩)
  have hl : 2*q*(L.card*(Tail.axis N).card) < n^2 := by
    apply Nat.lt_of_mul_lt_mul_left (a:=R)
    have hu : R*(Tail.axis (N/R+1)).card ≤ 7*n := by
      rw [Tail.size_axis]
      exact bins hr' (by omega)
    have ht : (Tail.axis N).card ≤ 3*n := by rw [Tail.size_axis];omega
    calc
      _ ≤ R*(2*q*((3*(A.card*(Tail.axis (N/R+1)).card))*(3*n))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul
            (lonely_count hr₀ N 3) ht))
      _ = 2*q*3*A.card*(R*(Tail.axis (N/R+1)).card)*(3*n) := by ring
      _ ≤ 2*q*3*A.card*(7*n)*(3*n) := by gcongr
      _ = 2*q*3*A.card*7*3*n^2 := by ring
      _ < R*n^2 := Nat.mul_lt_mul_of_pos_right hr (by positivity)
  have hc := Nat.mul_le_mul_left (2*q) ((card_le_card hb).trans (card_union_le _ _))
  rw [card_product,mul_add,mul_assoc 2 q,mul_assoc 2 q,mul_assoc 2 q] at hc
  change 2*q*F.card < n^2 at hn
  rw [mul_assoc 2 q] at hn hl
  omega

theorem inverse_window (hd : P.Travelling ω) (hs : P.Single ω) (he : P.Separated ω)
    (ha : ∀ i, P.speed ω i ∈ A) (q : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ {N J B : ℕ} {X Y : Finset ℤ}
      {E : Finset (ℤ × ℤ)} {Q D : ℤ → ℂ} {G : Set ℂ}, N ≤ n → P.RayPlot ω J N Q D G →
      X ⊆ Tail.axis N → Y ⊆ Tail.axis N → E ⊆ X ×ˢ Y → E ⊆ P.exchanges ω N n →
      n^2 ≤ q*E.card → LineBound (Y.image Q) B → C*B < n →
      Gift (X.image Q) (Y.image Q) (E.image (paired Q)) n C := by
  obtain ⟨R,H,hH⟩ := (glitches_small hd hs he ha (2*q)).exists
  let K := 3 + 2*q + 3*(2*H+1)^2
  obtain ⟨C,hC,hc⟩ := _root_.Directions.BandGap.Lift.Duo.inverse K
  refine ⟨C,hC,?_⟩
  filter_upwards [hH] with n hn
  intro N J B X Y E Q D G hN hQ hx hy hE hs' hq hB hcb
  have hn₀ := Nat.zero_lt_of_lt hcb
  let F := E \ P.glitches ω N n R H
  have hf : F ⊆ E := sdiff_subset
  have hv : F ⊆ P.exchanges ω N n := hf.trans hs'
  have hh : ∀ p ∈ F, P.Screen ω N R H p.1 p.2 := by
    intro p hp
    exact of_not_not fun h => (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨hv hp,h⟩)
  have ha' : ∀ Z ⊆ Tail.axis N, (Z.image Q).card ≤ K*n := by
    intro Z hz
    apply (card_image_le.trans (card_le_card hz)).trans
    rw [Tail.size_axis]
    exact (show 2*N+1 ≤ 3*n by omega).trans (Nat.mul_le_mul_right _ (by unfold K;omega))
  have hF : n^2 ≤ K*(F.image (paired Q)).card := by
    rw [card_image_of_injOn (hQ.pair_inj hv)]
    apply le_trans _ (Nat.mul_le_mul_right _ (show 2*q ≤ K by unfold K;omega))
    have hu := Nat.mul_le_mul_left (2*q)
      (show E.card ≤ F.card + (P.glitches ω N n R H).card from
        (card_le_card (show E ⊆ F ∪ P.glitches ω N n R H by
          intro p hp
          by_cases ht : p ∈ P.glitches ω N n R H
          · exact mem_union_right _ ht
          exact mem_union_left _ (mem_sdiff.mpr ⟨hp,ht⟩))).trans (card_union_le _ _))
    rw [mul_add,mul_assoc 2 q E.card] at hu
    have := hn N hN
    omega
  obtain ⟨u,v,hr⟩ := P.rows ω N R
  have hrec := hQ.record he hv hr hh
  have hw := (hQ.words he hd hn₀ hv hr hh).trans
    (Nat.mul_le_mul_right n (show 3*(2*H+1)^2 ≤ K by unfold K;omega))
  rcases hc hrec (paired_subset (hf.trans hE)) (ha' X hx) (ha' Y hy) hF hw hB hcb with
    ⟨d,Z,hZ,hz⟩|hh'
  · exact Or.inl ⟨d,Z,hZ.trans (Rich.parallel_mono (image_mono _ hf)),hz⟩
  exact Or.inr hh'

end Flow

end Directions.BandGap.Lift.Rank.Wild
