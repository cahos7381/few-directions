module

public import Directions.Rotation.Kinetic27Exchange

/-!
# Two separated persistent windows in a fast turn
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace Directions.Kinetic

open Slab Trace Filter
open scoped Topology


variable {ρ : Measure Plane} [IsFiniteMeasure ρ] {s t a c δ q R h : ℝ} {b : ℝ → ℝ}
    {X Y : Set ℝ}

/-- Total variation on a fixed horizontal mask. -/
def flow (ρ : Measure Plane) (s a t c : ℝ) (X : Set ℝ) :=
   ρ.real (symmDiff (below s a) (below t c) ∩ (Prod.fst ⁻¹' X))

theorem flow_mono (ρ : Measure Plane) [IsFiniteMeasure ρ] (s a t c : ℝ) (h : X ⊆ Y) :
    flow ρ s a t c X ≤ flow ρ s a t c Y :=
  measureReal_mono (inter_subset_inter_right _ (preimage_mono h))

theorem flow_band (hr : HorizontalBound ρ R) (hst : s < t)
    (hc : |c-a| ≤ R*|t-s|) (X : Set ℝ) :
    flow ρ s a t c X ≤ ρ.real (band s a ((2*R+1)*(t-s)) X) := by
  apply real_le_ae
  filter_upwards [hr] with p hp
  rintro ⟨hh,hx⟩
  have hk := mul_le_mul_of_nonneg_right hp (abs_nonneg (t-s))
  rw [← abs_mul,abs_of_pos (sub_pos.mpr hst),abs_le] at hk
  rw [abs_of_pos (sub_pos.mpr hst),abs_le] at hc
  refine ⟨hx,?_⟩
  rw [mem_Ioc,intercept]
  rcases mem_symmDiff.mp hh with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · have ha := (below_iff p).mp h₁
    have hb := lt_of_not_ge (mt (below_iff p).mpr h₂)
    constructor <;> linarith only [ha,hb,hk.1,hk.2,hc.1,hc.2,hst,abs_nonneg (p.1*(t-s)),
      mul_nonneg ((abs_nonneg _).trans hp) (sub_pos.mpr hst).le]
  have ha := (below_iff p).mp h₁
  have hb := lt_of_not_ge (mt (below_iff p).mpr h₂)
  constructor <;> linarith only [ha,hb,hk.1,hk.2,hc.1,hc.2,hst,
    mul_nonneg ((abs_nonneg _).trans hp) (sub_pos.mpr hst).le]

theorem separated_probes (h : FastAt ρ b s q) (hr : HorizontalBound ρ R)
    (hd : HasDerivAt b (deriv b s) s) (hq : q ≠ -deriv b s) :
    ∃ (u v : ℚ) (δ : ℝ), (u:ℝ) < v ∧ 0 < δ ∧ ∀ᶠ t in 𝓝[>] s,
      δ*(t-s) ≤ ρ.real (band s (b s) ((2*R+1)*(t-s)) (Iic (u:ℝ))) ∧
      δ*(t-s) ≤ ρ.real (band s (b s) ((2*R+1)*(t-s)) (Ioi (v:ℝ))) := by
  obtain ⟨δ,hδ,hh⟩ := h.exchange
  have hl : Tendsto (fun t => (b s-b t)/(t-s)) (𝓝[>] s) (𝓝 (-deriv b s)) := by
    simpa only [slope_def_field,← neg_div,neg_sub] using
      ((hasDerivAt_iff_tendsto_slope.mp hd).neg.mono_left (nhdsGT_le_nhdsNE s))
  have hu (t : ℝ) (ht : Exchange ρ s (b s) t (b t) q (δ*|t-s|)) (hst : s < t) (X : Set ℝ) :
      flow ρ s (b s) t (b t) X ≤ ρ.real (band s (b s) ((2*R+1)*(t-s)) X) :=
    flow_band hr hst (ht.intercept_bound (by positivity) hr) _
  rcases lt_or_gt_of_ne hq with hq|hq
  · obtain ⟨u,hu₁,hu₂⟩ := exists_rat_btwn hq
    obtain ⟨v,hv₁,hv₂⟩ := exists_rat_btwn hu₂
    refine ⟨u,v,δ,hv₁,hδ,?_⟩
    filter_upwards [hh.filter_mono (nhdsGT_le_nhdsNE s),eventually_mem_nhdsWithin,
      hl.eventually (eventually_gt_nhds hv₂)] with t ht hst hv
    change s < t at hst
    constructor
    · apply le_trans _ (hu t ht hst _)
      rw [← abs_of_pos (sub_pos.mpr hst)]
      exact ht.left.le.trans (flow_mono _ _ _ _ _ (Iic_subset_Iic.mpr hu₁.le))
    apply le_trans _ (hu t ht hst _)
    rw [← abs_of_pos (sub_pos.mpr hst)]
    apply ht.gain.le.trans
    refine measureReal_mono ?_
    intro p hp
    exact ⟨mem_symmDiff.mpr (.inr hp),hv.trans (gained_coord hst hp)⟩
  obtain ⟨v,hv₁,hv₂⟩ := exists_rat_btwn hq
  obtain ⟨u,hu₁,hu₂⟩ := exists_rat_btwn hv₁
  refine ⟨u,v,δ,hu₂,hδ,?_⟩
  filter_upwards [hh.filter_mono (nhdsGT_le_nhdsNE s),eventually_mem_nhdsWithin,
    hl.eventually (eventually_lt_nhds hu₁)] with t ht hst hv
  change s < t at hst
  constructor
  · apply le_trans _ (hu t ht hst _)
    rw [← abs_of_pos (sub_pos.mpr hst)]
    apply ht.loss.le.trans
    refine measureReal_mono ?_
    intro p hp
    exact ⟨mem_symmDiff.mpr (.inl hp),((lost_coord hst hp).trans hv).le⟩
  apply le_trans _ (hu t ht hst _)
  rw [← abs_of_pos (sub_pos.mpr hst)]
  exact ht.right.le.trans (flow_mono _ _ _ _ _ (Ioi_subset_Ioi hv₂.le))


def Twins (ρ : Measure Plane) (s a : ℝ) : Prop :=
  ∃ (u v : ℚ) (m : ℝ), (u:ℝ) < v ∧ 0 < m ∧ ∀ᶠ h in 𝓝[>] (0:ℝ),
    m ≤ bandMass ρ s a (Iic (u:ℝ)) h ∧ m ≤ bandMass ρ s a (Ioi (v:ℝ)) h

theorem FastAt.twins (h : FastAt ρ b s q) (hr : HorizontalBound ρ R) (hR : 0 ≤ R)
    (hd : HasDerivAt b (deriv b s) s) (hq : q ≠ -deriv b s) :
    Twins ρ s (b s) := by
  obtain ⟨u,v,δ,huv,hδ,hh⟩ := separated_probes h hr hd hq
  let K := 2*R+1
  have hK : 0 < K := by dsimp [K]; positivity
  have ht : Tendsto (fun h => s+h/K) (𝓝[>] (0:ℝ)) (𝓝[>] s) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · simpa only [zero_div,add_zero,id_eq] using
        ((tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ))
          (s := Ioi 0))).div_const K).const_add s
    filter_upwards [eventually_mem_nhdsWithin] with h hh
    exact lt_add_of_pos_right _ (div_pos hh hK)
  refine ⟨u,v,δ/(2*K),huv,by positivity,?_⟩
  filter_upwards [ht.eventually hh,eventually_mem_nhdsWithin] with h hx hp
  change 0 < h at hp
  rw [add_sub_cancel_left,show (2*R+1)*(h/K) = h from mul_div_cancel₀ h hK.ne'] at hx
  unfold bandMass
  rw [le_div_iff₀ (by positivity),le_div_iff₀ (by positivity),
    show δ/(2*K)*(2*h) = δ*(h/K) by field_simp]
  exact hx

end Directions.Kinetic
