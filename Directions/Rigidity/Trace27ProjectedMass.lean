module

public import Directions.Rigidity.Trace27ProjectTests

/-!
# Exact projected proportions in almost every ordinary row
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

namespace LayerBridge

open Filter Directions.Trace.Chord CutKernel SampleScreen Mantle
open scoped Topology Classical

variable {μ : Measure ℂ} [IsFiniteMeasure μ] {σ : Measure ℝ} {S T : Set ℂ}
    {G : Set ℝ} {o : ℂ} {s t x H : ℝ}
variable {C : ℝ} {𝒜 : Set (Set ℂ)} {R : (ℂ → ℝ) → ℂ → ℝ} {f g : ℂ → ℝ}
variable {A : Set ℂ} {J X Y : Set ℝ} {r L : ℝ} {F : ℂ → ENNReal}

theorem exact_proportion (hh : 0 ≤ H) (hb : HorizontalBound (centered μ o) H)
    (hA : MeasurableSet A) (hf : Fraction μ f) (hl : f ≤ᵐ[μ] mark A)
    (hr : 0 ≤ r) (hp : Projects (μ.restrict A) (projection s) f (fun _ => r)) :
    ∀ᵐ t : ℝ,mass (part μ o H s f t) = r * mass (part μ o H s (mark A) t) := by
  have hm := (fraction_mark (μ := μ) hA).measurable.ennreal_ofReal
  have he : rowSum μ o H s (fun p => ENNReal.ofReal (f p)) =ᵐ[volume]
      fun t => ENNReal.ofReal r * rowSum μ o H s (fun p => ENNReal.ofReal (mark A p)) t := by
    apply ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite
      (rowSum_meas _ _ _ _ hf.measurable.ennreal_ofReal) ((rowSum_meas _ _ _ _ hm).const_mul _)
    intro D hd _
    rw [lintegral_const_mul _ (rowSum_meas _ _ _ _ hm),
      rowSum_in hh hb s hf.measurable.ennreal_ofReal hd,rowSum_in hh hb s hm hd,
      only_in hA hf hl,mark_in _ hA]
    exact test_shift o (hd.inter (certified_meas μ o H s)) hf hr hp
  filter_upwards [he] with t ht
  rw [mass,mass,Measure.real,Measure.real,part_apply,part_apply,ht,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hr]

theorem rowSum_mark (hh : 0 ≤ H) (hb : HorizontalBound (centered μ o) H)
    (hA : MeasurableSet A) (s : ℝ) :
    (∫⁻ t, rowSum μ o H s (fun p => ENNReal.ofReal (mark A p)) t) =
      μ (eligible μ o H s ∩ A) := by
  rw [rowSum_integral hh hb s (fraction_mark (μ := μ) hA).measurable.ennreal_ofReal,
    mark_in _ hA]

theorem mass_integrable (hh : 0 ≤ H) (hb : HorizontalBound (centered μ o) H)
    (hA : MeasurableSet A) (s : ℝ) :
    Integrable (fun t => mass (part μ o H s (mark A) t)) volume := by
  have hm := rowSum_meas μ o H s (fraction_mark (μ := μ) hA).measurable.ennreal_ofReal
  simp_rw [mass,Measure.real,part_apply]
  apply integrable_toReal_of_lintegral_ne_top hm.aemeasurable
  rw [rowSum_mark hh hb hA]
  exact measure_ne_top _ _

theorem mass_integral (hh : 0 ≤ H) (hb : HorizontalBound (centered μ o) H)
    (hA : MeasurableSet A) (hl : A ⊆ eligible μ o H s) :
    (∫ t,mass (part μ o H s (mark A) t)) = μ.real A := by
  have hm := rowSum_meas μ o H s (fraction_mark (μ := μ) hA).measurable.ennreal_ofReal
  have ht : ∀ᵐ t : ℝ,rowSum μ o H s (fun p => ENNReal.ofReal (mark A p)) t < ⊤ := by
    filter_upwards [part_finite hh hb s (fraction_mark hA)] with t ht
    rw [← part_apply]
    exact measure_lt_top _ _
  simp_rw [mass,Measure.real,part_apply]
  rw [integral_toReal hm.aemeasurable ht,rowSum_mark hh hb hA,inter_eq_self_of_subset_right hl]

end LayerBridge

end Trace
end Directions
