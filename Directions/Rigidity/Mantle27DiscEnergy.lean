module

public import Directions.Rigidity.Mantle27DiscGreen
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

/-!
# Regularized interaction energies of compactly supported measures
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

def probe (r : ℝ) (ν : Measure ℂ) (z : ℂ) := ∫ w, clipped r z w ∂ν

def energy (r : ℝ) (μ ν : Measure ℂ) :=
  ∫ p, Function.uncurry (clipped r) p ∂μ.prod ν

omit [IsFiniteMeasure μ] in
theorem BoundedMass.of_compact (hk : IsCompact K) (hc : ∀ᵐ z ∂μ, z ∈ K) :
    BoundedMass μ := by
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn continuous_id.continuousOn
  exact ⟨B,hc.mono fun _ hw => hB _ hw⟩

omit [IsFiniteMeasure μ] [IsFiniteMeasure ν] in
theorem BoundedMass.mono (h : BoundedMass μ) (hv : ν ≤ μ) : BoundedMass ν := by
  obtain ⟨B,hb⟩ := h
  exact ⟨B,ae_mono hv hb⟩

theorem clipped_prod_int (hb : BoundedMass μ) (hn : BoundedMass ν) (hr : 0 < r) :
    Integrable (Function.uncurry (clipped r)) (μ.prod ν) := by
  obtain ⟨B,hB⟩ := hb
  obtain ⟨D,hD⟩ := hn
  obtain ⟨M,hM⟩ := ((isCompact_closedBall (0:ℂ) B).prod
    (isCompact_closedBall (0:ℂ) D)).exists_bound_of_continuousOn (continuous_clipped hr).continuousOn
  apply Integrable.of_bound (continuous_clipped hr).aestronglyMeasurable M
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hB,
    Measure.quasiMeasurePreserving_snd.ae hD] with p h₁ h₂
  exact hM p ⟨by simpa using h₁,by simpa using h₂⟩

theorem energy_probe (hb : BoundedMass μ) (hn : BoundedMass ν) (hr : 0 < r) :
    energy r μ ν = ∫ z, probe r ν z ∂μ :=
  integral_prod _ (clipped_prod_int hb hn hr)

theorem probe_int (hb : BoundedMass μ) (hn : BoundedMass ν) (hr : 0 < r) :
    Integrable (probe r ν) μ :=
  (clipped_prod_int hb hn hr).integral_prod_left

theorem energy_symm (hb : BoundedMass μ) (hn : BoundedMass ν) (hr : 0 < r) :
    energy r μ ν = energy r ν μ := by
  rw [energy_probe hb hn hr,energy_probe hn hb hr]
  unfold probe
  rw [integral_integral_swap (clipped_prod_int hb hn hr)]
  exact integral_congr_ae (ae_of_all _ fun w => integral_congr_ae (ae_of_all _ fun z => by
    unfold clipped; rw [norm_sub_rev]))

theorem clipped_mono (hr : 0 < r) (ht : r ≤ t) (z w : ℂ) : clipped r z w ≤ clipped t z w :=
  log_le_log (hr.trans_le (le_max_left _ _)) (max_le_max ht le_rfl)

theorem energy_mono (hb : BoundedMass μ) (hn : BoundedMass ν) (hr : 0 < r) (ht : r ≤ t) :
    energy r μ ν ≤ energy t μ ν :=
  integral_mono (clipped_prod_int hb hn hr) (clipped_prod_int hb hn (hr.trans_le ht))
    (fun p => clipped_mono hr ht p.1 p.2)

theorem probe_mono (hn : BoundedMass ν) (hr : 0 < r) (ht : r ≤ t) (z : ℂ) :
    probe r ν z ≤ probe t ν z :=
  integral_mono (hn.clipped_int hr z) (hn.clipped_int (hr.trans_le ht) z)
    (fun w => clipped_mono hr ht z w)

theorem probe_majorizes (hn : BoundedMass ν) (hr : 0 < r)
    (hz : RegularAt ν z) : potential ν z ≤ probe r ν z :=
  (hn.submean hr hz).trans_eq (hn.circle hr z)

end Disc

end Directions.Mantle
