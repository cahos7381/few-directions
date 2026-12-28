module

public import Directions.Rigidity.Mantle27KernelWeak

/-!
# A local measure test forces a pointwise lower-limit bound
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle


open Metric
variable {μ : Measure ℝ} {U E : Set ℝ} {s q : ℝ}

def enlarged (r : ℝ) := (1+r)*r

theorem enlarged_tendsto : Tendsto enlarged (𝓝[>] 0) (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa [enlarged] using (show Continuous enlarged by unfold enlarged; fun_prop).tendsto 0
  filter_upwards [self_mem_nhdsWithin] with r hr
  change 0 < r at hr
  change 0 < (1+r)*r
  positivity

theorem enlarged_gt {r : ℝ} (hr : 0 < r) : r < enlarged r := by
  unfold enlarged
  nlinarith

/-- The outer test radius can be any slightly larger radius contained in U.
To avoid boundary conventions take r' = (1+r)r when passing to densities. -/
def Blanket (μ : Measure ℝ) (U E : Set ℝ) (q : ℝ) : Prop :=
  ∀ s ∈ U, ∀ r r' : ℝ, 0 < r → r < r' → closedBall s r' ⊆ U →
    q * volume.real (E ∩ closedBall s r) ≤ μ.real (closedBall s r')

theorem density_on (he : MeasurableSet E) :
    ∀ᵐ s : ℝ, s ∈ E →
      Tendsto (fun r => volume.real (E ∩ closedBall s r)/(2*r)) (𝓝[>] 0) (𝓝 1) := by
  filter_upwards [Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet volume he]
    with s hs hx
  rw [indicator_of_mem hx,Pi.one_apply] at hs
  have ht := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hs
  rw [ENNReal.toReal_one] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  change 0 < r at hr
  simp only [Function.comp_apply,ENNReal.toReal_div,measureReal_def]
  rw [Real.volume_closedBall,ENNReal.toReal_ofReal (by positivity)]

theorem Blanket.ae [IsFiniteMeasure μ] (h : Blanket μ U E q)
    (hu : IsOpen U) (he : MeasurableSet E) :
    ∀ᵐ s : ℝ, s ∈ U → s ∈ E → q ≤ (μ.rnDeriv volume s).toReal := by
  filter_upwards [boxData_ae μ,density_on he] with s ha hb hs hx
  have h₁ := (hb hx).const_mul q
  have h₂ := (ha.limit.comp enlarged_tendsto).mul
    ((tendsto_const_nhds (x := (1:ℝ))).add (tendsto_nhdsWithin_of_tendsto_nhds
      (continuous_id.tendsto (0:ℝ)) (s := Ioi 0)))
  rw [mul_one] at h₁
  simp only [id_eq,add_zero,mul_one] at h₂
  refine le_of_tendsto_of_tendsto h₁ h₂ ?_
  obtain ⟨δ,hδ,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hu.mem_nhds hs)
  filter_upwards [self_mem_nhdsWithin,
    (tendsto_nhds_of_tendsto_nhdsWithin enlarged_tendsto).eventually (gt_mem_nhds hδ)]
    with r hr hd
  change 0 < r at hr
  have hl := h s hs r (enlarged r) hr (enlarged_gt hr)
    ((closedBall_subset_closedBall (le_of_lt hd)).trans hsub)
  simp only [Function.comp_apply,boxMean]
  rw [← mul_div_assoc,show μ.real (closedBall s (enlarged r)) / (2*enlarged r) * (1+r) =
    μ.real (closedBall s (enlarged r)) / (2*r) by unfold enlarged; field_simp]
  exact div_le_div_of_nonneg_right hl (by positivity)

end Directions.Mantle
