module

public import Directions.Rigidity.Mantle27Height
public import Directions.Rigidity.Mantle27Normal

/-!
# Matching the unnormalized maximal energy to the vertical loss
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle

open Metric Real
open scoped ComplexConjugate
variable {W V U : Set ℝ} {H : ℝ → ℝ → ℝ} {G : ℂ → ℝ}
  {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {C T x h t : ℝ}

def realTrace (μ : Measure ℝ) (H : ℝ → ℝ → ℝ) (W : Set ℝ) (x : ℝ) :=
  W.indicator (fun s => (H s 0 + rayPotential μ s 0)/π) x

def heightLoss (H : ℝ → ℝ → ℝ) (W : Set ℝ) (x h : ℝ) :=
  W.indicator (fun s => (H s 0-H s h)/(π*h)) x

omit [IsFiniteMeasure ν] in
theorem HeightBounds.realTrace_measurable (hb : HeightBounds H ν W C T)
    (hw : MeasurableSet W) (μ : Measure ℝ) [SFinite μ] :
    Measurable (realTrace μ H W) :=
  ((hb.real.add (rayPotential_measurable μ 0)).div_const _).indicator hw

omit [IsFiniteMeasure ν] in
theorem HeightBounds.heightLoss_measurable (hb : HeightBounds H ν W C T)
    (hw : MeasurableSet W) (hh : h ∈ Ioo (0:ℝ) T) :
    Measurable (fun x => heightLoss H W x h) :=
  ((hb.real.sub (hb.upper_half h hh).1).div_const _).indicator hw

omit [IsFiniteMeasure ν] in
theorem HeightBounds.heightLoss_continuous (hb : HeightBounds H ν W C T) (x : ℝ) :
    ContinuousOn (heightLoss H W x) (Ioo (0:ℝ) T) := by
  by_cases hx : x ∈ W
  · have he : heightLoss H W x = (fun h => (H x 0 - H x h)/(π*h)) := by
      ext
      rw [heightLoss,indicator_of_mem hx]
    rw [he]
    exact (continuousOn_const.sub (hb.continuous x hx)).div
      (continuousOn_const.mul continuousOn_id)
      (fun h hh => mul_ne_zero pi_ne_zero (ne_of_gt hh.1))
  have he : heightLoss H W x = (fun _ => 0) := by
    ext
    rw [heightLoss,indicator_of_notMem hx]
  rw [he]
  exact continuousOn_const

theorem HeightBounds.realTrace_int (hb : HeightBounds H ν W C T)
    (hw : MeasurableSet W) (hv : IsCompact V) (hs : W ⊆ V)
    (μ : Measure ℝ) [IsFiniteMeasure μ] : Integrable (realTrace μ H W) := by
  have hW : volume W ≠ ⊤ := ne_top_of_le_ne_top hv.measure_lt_top.ne (measure_mono hs)
  have h₁ := hb.real_int hw hW
  have h₂ := (rayPotential_integrable μ hv).mono_set hs
  exact (integrable_indicator_iff hw).mpr ((h₁.fun_add h₂).div_const _)

omit [IsFiniteMeasure ν] in
theorem HeightBounds.heightLoss_error (hb : HeightBounds H ν W C T) :
    ∃ e : ℝ → ℝ, Tendsto e (𝓝[>] 0) (𝓝 0) ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), 0 ≤ e t ∧ ∀ x : ℝ, ∀ h ∈ Ioc (0:ℝ) t, -e t ≤ heightLoss H W x h := by
  obtain ⟨e,he,ha⟩ := hb.bounds
  refine ⟨fun t => e t/π,by simpa using he.div_const π,?_⟩
  filter_upwards [ha] with t ht
  have hn := div_nonneg ht.1 pi_pos.le
  refine ⟨hn,?_⟩
  intro x h hh
  by_cases hx : x ∈ W
  · rw [heightLoss,indicator_of_mem hx]
    have hpos := hh.1
    change 0 < h at hpos
    field_simp
    linarith only [(ht.2 x hx h hh).1]
  rw [heightLoss,indicator_of_notMem hx]
  exact neg_nonpos.mpr hn

end Directions.Mantle
