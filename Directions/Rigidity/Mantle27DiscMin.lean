module

public import Directions.Rigidity.Mantle27DiscEdge

/-!
# The logarithmic minimum principle for a compactly supported probability
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle


namespace Disc

open Real Metric
variable {μ ν ρ : Measure ℂ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ρ]
  {B r t R c C e : ℝ} {z w a : ℂ} {F : ℂ → ℂ} {K D : Set ℂ} {u g : ℂ → ℝ}

open BandGap

theorem lower_trace (hk : IsCompact K) (hs : ∀ᵐ z ∂ν, z ∈ K)
    (hreg : ∀ z, RegularAt ν z) (hfloor : ∀ z ∈ K, e ≤ potential ν z)
    (ha : a ∈ K) {ε : ℝ} (he : 0 < ε) : ∀ᶠ z in 𝓝 a, e - potential ν z < ε := by
  filter_upwards [(edge_tendsto (hreg a)).eventually (gt_mem_nhds he)] with z hz
  obtain ⟨x,hx,hm⟩ := hk.exists_isMinOn ⟨a,ha⟩
    (continuous_const.sub continuous_id |>.norm : Continuous (fun y => ‖z-y‖)).continuousOn
  have hd : ∀ᵐ w ∂ν, kernel x w - kernel z w ≤ edgeError a z w := by
    filter_upwards [hs,(hreg z).2,(hreg x).2] with w hw hn ht
    exact edge_compare (hm ha) (hm hw) hn ht
  apply lt_of_le_of_lt _ hz
  apply (sub_le_sub_right (hfloor x hx) _).trans
  rw [potential,potential,← integral_sub (hreg x).1 (hreg z).1]
  exact integral_mono_ae ((hreg x).1.sub (hreg z).1) (edge_int _ _ _) hd

theorem reverse_submean (hb : BoundedMass ν) (hs : ∀ᵐ z ∂ν, z ∈ K)
    (D : Set ℂ) (e : ℝ) : SubmeanOn ((fun _ => e) - potential ν) (D \ K) := by
  intro z r hr ht
  have h := hb.off_K_mean hs hr (fun _ hw => (ht (ball_subset_closedBall hw)).2)
  have hi := hb.circle_int hr z
  have hc := circleIntegrable_const e z r
  refine ⟨hc.sub hi,?_⟩
  rw [circleAverage_sub hc hi,h,circleAverage_const,Pi.sub_apply]

omit [IsFiniteMeasure ν] in
theorem planar_minimum [IsProbabilityMeasure ν]
    (hk : IsCompact K) (hs : ∀ᵐ z ∂ν, z ∈ K)
    (hreg : ∀ z, RegularAt ν z) (hfloor : ∀ z ∈ K, e ≤ potential ν z)
    (x : ℂ) : e ≤ potential ν x := by
  have hb := BoundedMass.of_compact hk hs
  obtain ⟨B,hB⟩ := hb
  let R := ‖x‖ + |B| + Real.exp e
  have hx : x ∈ closedBall (0:ℂ) R := by
    rw [mem_closedBall,dist_zero_right]
    unfold R
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans (le_add_of_nonneg_right (exp_pos _).le)
  have h₀ : BoundedMass ν := ⟨B,hB⟩
  by_cases h : x ∈ K
  · exact hfloor x h
  apply sub_nonpos.mp
  change (((fun _ : ℂ => e) - potential ν) : ℂ → ℝ) x ≤ 0
  refine perforated hk.isClosed ?_ (reverse_submean h₀ hs (ball (0:ℂ) R) e) ?_ ?_ x ⟨hx,h⟩
  · intro y hy
    exact continuousWithinAt_const.sub
      (h₀.off_continuous hs hk.isClosed hy.2).continuousWithinAt
  · intro y hy ε he
    exact eventually_nhdsWithin_of_eventually_nhds (lower_trace hk hs hreg hfloor hy.2 he)
  intro y hy
  apply sub_nonpos.mpr
  have hu : ∀ᵐ z ∂ν, e ≤ kernel y z := by
    filter_upwards [hB] with z hz
    have he : Real.exp e ≤ ‖y-z‖ := by
      rw [mem_sphere,dist_zero_right] at hy
      unfold R at hy
      linarith only [hy,le_abs_self B,hz,norm_sub_norm_le y z,norm_nonneg x]
    exact (le_log_iff_exp_le ((exp_pos _).trans_le he)).mpr he
  simpa [potential] using integral_mono_ae (integrable_const _) (hreg y).1 hu

omit [IsFiniteMeasure ν] in
theorem Optimum.floor [IsProbabilityMeasure ν] (h : Optimum K ν e) (z : ℂ) :
    e ≤ potential ν z :=
  planar_minimum h.live_compact (live_ae ν) h.regular (fun _ hz => (h.regular_live hz).2) z

omit [IsFiniteMeasure ν] in
theorem Optimum.equilibrium [IsProbabilityMeasure ν] (h : Optimum K ν e) :
    Equilibrium K ν e :=
  ⟨h.carried,h.regular,h.floor,h.flat⟩

end Disc

end Directions.Mantle
