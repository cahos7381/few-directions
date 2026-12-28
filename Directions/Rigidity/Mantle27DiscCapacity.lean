module

public import Directions.Rigidity.Mantle27DiscChoice

/-!
# The exact capacity condition for all Borel probability competitors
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

omit [IsFiniteMeasure ν] [IsFiniteMeasure ρ] in
theorem Optimum.approx (h : Optimum K ν e) [IsProbabilityMeasure ρ]
    (hρ : ∀ᵐ z ∂ρ, z ∈ K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ energy r ρ ρ < e + δ := by
  by_contra! hn
  exact (lt_add_of_pos_right e hδ).not_ge (h.best ρ hρ (e+δ) hn)

omit [IsFiniteMeasure ν] in
theorem Equilibrium.energy_eq (h : Equilibrium K ν e) [IsProbabilityMeasure ν] :
    (∫ z, ∫ w, log ‖z-w‖ ∂ν ∂ν) = e := by
  change (∫ z, potential ν z ∂ν) = e
  rw [integral_congr_ae (show potential ν =ᵐ[ν] (fun _ => e) from h.flat)]
  simp

omit [IsFiniteMeasure ν] in
theorem Optimum.energy_limit (h : Optimum K ν e) [IsProbabilityMeasure ν] :
    Tendsto (fun r => energy r ν ν) (𝓝[>] 0) (𝓝 e) := by
  apply tendsto_order.mpr
  refine ⟨fun a ha => ?_,fun b hb => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact ha.trans_le (h.lower r hr)
  obtain ⟨t,ht,he⟩ := h.approx h.carried (sub_pos.mpr hb)
  rw [add_sub_cancel] at he
  filter_upwards [Ioo_mem_nhdsGT ht] with r hr
  exact (energy_mono h.bounded h.bounded hr.1 hr.2.le).trans_lt he

end Disc

end Directions.Mantle
