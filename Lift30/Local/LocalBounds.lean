module

public import Lift30.Local.LocalRow

/-!
# Localizing the two matched counts

Whenever either test is nonzero, both initial ranks and the exchange
label belong to a common fixed multiple of the sample size. The proof
uses no uniform moment bound for the vertical or conjugate marks.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
namespace Directions.BandGap.Lift

variable {F Z : Type*} [MetricSpace F] [MetricSpace Z]

theorem marked_coordinates_bounded {G : RankTest (Marks F) Z} (hs : HasCompactSupport G) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ p ∈ tsupport G, |p.1.1.1| ≤ H ∧ |p.1.1.2| ≤ H := by
  have hc : IsCompact (tsupport G) := hs
  obtain ⟨a,ha⟩ := hc.bddAbove_image continuous_fst.fst.fst.abs.continuousOn
  obtain ⟨b,hb⟩ := hc.bddAbove_image continuous_fst.fst.snd.abs.continuousOn
  refine ⟨max 1 (max a b),le_max_left _ _,fun p hp => ?_⟩
  exact ⟨le_max_of_le_right (le_max_of_le_left (ha (mem_image_of_mem _ hp))),
    le_max_of_le_right (le_max_of_le_right (hb (mem_image_of_mem _ hp)))⟩

theorem marked_gap_bounded {G : RankTest (Marks F) Z} (hs : HasCompactSupport G)
    (hne : ∀ p ∈ tsupport G, p.1.2.1.1 ≠ p.1.2.2.1) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ p ∈ tsupport G, |p.1.2.2.1-p.1.2.1.1|⁻¹ ≤ H := by
  have hc : IsCompact (tsupport G) := hs
  have hh : ContinuousOn (fun p => |p.1.2.2.1-p.1.2.1.1|⁻¹) (tsupport G) :=
    (continuous_fst.snd.snd.fst.sub continuous_fst.snd.fst.fst).abs.continuousOn.inv₀
      (fun p hp => abs_ne_zero.mpr (sub_ne_zero.mpr (hne p hp).symm))
  obtain ⟨a,ha⟩ := hc.bddAbove_image hh
  exact ⟨max 1 a,le_max_left _ _,fun p hp => le_max_of_le_right (ha (mem_image_of_mem _ hp))⟩

theorem abs_le_of_normalized {x H : ℝ} {N : ℕ} (hn : 0 < N)
    (h : |x/N| ≤ H) : |x| ≤ H*N := by
  have hn' : 0 < (N:ℝ) := by exact_mod_cast hn
  rwa [abs_div,abs_of_pos hn',div_le_iff₀ hn'] at h

theorem CrossingRow.label_bound (r : CrossingRow) {H B : ℝ} {N : ℕ} {i j : ℤ}
    (hn : 0 < N) (hi : |(i:ℝ)/N| ≤ H) (hj : |(j:ℝ)/N| ≤ H)
    (hne : r.v i ≠ r.v j) (hgap : |r.v j-r.v i|⁻¹ ≤ B) :
    |(r.label i j:ℝ)| ≤ r.C*(1+r.C*(2+2*H)*B)*N := by
  have hn' : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  have hu : |r.u j-r.u i| ≤ r.C*(2+2*H)*N := by
    apply le_trans (abs_sub _ _)
    apply le_trans (add_le_add (r.growth j) (r.growth i))
    rw [← mul_add,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ r.positive.le
    linarith only [abs_le_of_normalized hn hi,abs_le_of_normalized hn hj,hn']
  have ht : |r.clock (r.label i j)| ≤ r.C*(2+2*H)*N*B := by
    have he : |r.u j-r.u i| * |r.v j-r.v i|⁻¹ = |r.clock (r.label i j)| := by
      rw [r.meet,abs_mul,mul_comm |r.v j-r.v i|,
        mul_inv_cancel_right₀ (abs_ne_zero.mpr (sub_ne_zero.mpr hne.symm))]
    rw [← he]
    exact mul_le_mul hu hgap (inv_nonneg.mpr (abs_nonneg _)) ((abs_nonneg _).trans hu)
  apply le_trans (r.properClock _)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ r.positive.le
  linarith only [hn',ht]

theorem CrossingRow.event_bound (r : CrossingRow) {H : ℝ} {N : ℕ} {i j : ℤ}
    (hn : 0 < N) (hi : |(r.rank i (r.label i j):ℝ)/N| ≤ H)
    (hk : |(r.label i j:ℝ)/N| ≤ H) :
    |(i:ℝ)| ≤ (2*H+1)*N ∧ |(j:ℝ)| ≤ (2*H+1)*N := by
  have hn' : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  let k := r.label i j
  have hj' : |(r.rank j k:ℝ)| ≤ 1+H*N := by
    have ht := abs_sub_le (r.rank j k:ℝ) (r.rank i k) 0
    rw [sub_zero,sub_zero,abs_sub_comm (r.rank j k:ℝ)] at ht
    exact ht.trans (add_le_add (r.near _ _) (abs_le_of_normalized hn hi))
  have hh (l : ℤ) (hl : |(r.rank l k:ℝ)| ≤ 1+H*N) : |(l:ℝ)| ≤ (2*H+1)*N := by
    have ht := abs_sub_le (l:ℝ) (r.rank l k) 0
    rw [sub_zero,sub_zero,abs_sub_comm (l:ℝ)] at ht
    apply le_trans ht
    apply le_trans (add_le_add ((r.move l k).trans (abs_le_of_normalized hn hk)) hl)
    linarith only [hn']
  exact ⟨hh i ((abs_le_of_normalized hn hi).trans (le_add_of_nonneg_left zero_le_one)),hh j hj'⟩

theorem CrossingRow.localization [CompactSpace Z] (r : CrossingRow)
    {G : RankTest (Marks F) Z} (hs : HasCompactSupport G)
    (hgate : ∀ p ∈ tsupport G, 0 < offDiagonal p.1) (d : F → F → Z → Z) :
    ∃ R : ℕ, ∀ (N : ℕ), 0 < N → ∀ (V : ℤ → F) (Y : ℤ × ℤ → Z) (S : ℤ → Z) (p : ℤ × ℤ),
      G (r.start V N Y p) ≠ G (markedMap (fun q => q.1.1) (fun q => q.2.1)
        (fun q => d q.1.2 q.2.2) (r.event V N S p)) →
      p.1 ∈ intWindow R N ∧ p.2 ∈ intWindow R N ∧
        |(r.label p.1 p.2:ℝ)| ≤ R*N ∧ p.1 ≠ p.2 := by
  have hne (p : MarkedPair F Z) (hp : p ∈ tsupport G) : p.1.2.1.1 ≠ p.1.2.2.1 :=
    dist_pos.mp (pos_of_mul_pos_left (hgate p hp) dist_nonneg)
  let map := markedMap (fun q : Marks F => q.1.1) (fun q => q.2.1) (fun q => d q.1.2 q.2.2)
  have hpb : HasCompactSupport (G ∘ map) :=
    compact_pullback continuous_fst.fst continuous_snd.fst hs hne
  obtain ⟨A,_,ha⟩ := marked_coordinates_bounded hs
  obtain ⟨B,_,hgap⟩ := marked_gap_bounded hs hne
  obtain ⟨C,hc,ht⟩ := marked_coordinates_bounded hpb
  obtain ⟨R,hR⟩ := exists_nat_gt (max (max A (r.C*(1+r.C*(2+2*A)*B))) (2*C+1))
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hR
  obtain ⟨h₃,h₄⟩ := max_lt_iff.mp h₁
  refine ⟨R,fun N hn V Y S p hp => ?_⟩
  rw [intWindow_mem,intWindow_mem]
  have hscale {x y : ℝ} (h : |x| ≤ y*N) (hy : y < R) : |x| ≤ R*N :=
    h.trans (mul_le_mul_of_nonneg_right hy.le (Nat.cast_nonneg N))
  by_cases hz : G (r.start V N Y p) = 0
  · have ht' : r.event V N S p ∈ tsupport (G ∘ map) :=
      subset_tsupport _ (show (G ∘ map) (r.event V N S p) ≠ 0 from hp.symm.trans_eq hz)
    obtain ⟨hi,hk⟩ := ht _ ht'
    have hdiff : r.v p.1 ≠ r.v p.2 :=
      hne (map (r.event V N S p)) (subset_tsupport _ (hp.symm.trans_eq hz))
    obtain ⟨hj,hl⟩ := r.event_bound (i := p.1) (j := p.2) hn hi hk
    exact ⟨hscale hj h₂,hscale hl h₂,hscale (abs_le_of_normalized hn hk) (by linarith),
      fun he => hdiff (congrArg r.v he)⟩
  have hh := subset_tsupport G (show r.start V N Y p ∈ Function.support G from hz)
  obtain ⟨hi,hj⟩ := ha _ hh
  have hd : r.v p.1 ≠ r.v p.2 := hne _ hh
  exact ⟨hscale (abs_le_of_normalized hn hi) h₃,hscale (abs_le_of_normalized hn hj) h₃,
    hscale (r.label_bound hn hi hj hd (hgap _ hh)) h₄,fun he => hd (congrArg r.v he)⟩

end Directions.BandGap.Lift
