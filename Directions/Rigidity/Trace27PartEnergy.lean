module

public import Directions.Rigidity.Trace27Stencil

/-!
# Product weights and distance energy on ordinary slices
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
variable {α β γ : Measure ℝ}

theorem row_box (hh : 0 ≤ H) (hb : HorizontalBound (centered μ o) H) (s : ℝ) :
    ∀ᵐ t : ℝ,InBox (row μ o H s t) H :=
  (field_neg hh hb s).mono fun _ ht => ordinary_box ht hb

theorem len_measurable : Measurable len := by unfold len; fun_prop

theorem len_integrable [IsFiniteMeasure α] [IsFiniteMeasure β]
    (ha : InBox α H) (hb : InBox β H) :
    Integrable len (α.prod β) := ((hb.coord.comp_snd α).sub (ha.coord.comp_fst β)).abs

theorem energy_prod [IsFiniteMeasure α] [IsFiniteMeasure β]
    (ha : InBox α H) (hb : InBox β H) :
    energy α β = ∫ z,len z ∂α.prod β := by
  rw [integral_prod _ (len_integrable ha hb)]
  simp only [energy,value,len,abs_sub_comm]

theorem energy_difference [IsFiniteMeasure α] [IsFiniteMeasure β]
    (ha : InBox α H) (hb : InBox β H) (hl : α ≤ β) :
    energy α (β-α) = energy α β - energy α α := by
  have hd := hb.mono (Measure.sub_le : β-α ≤ β)
  apply eq_sub_of_add_eq
  rw [energy_prod ha hd,energy_prod ha ha,energy_prod ha hb,
    ← integral_add_measure (len_integrable ha hd) (len_integrable ha ha),
    ← Measure.prod_add,Measure.sub_add_cancel_of_le hl]

theorem cost_prod (μ : Measure ℂ) [IsFiniteMeasure μ] (o : ℂ) (H s t : ℝ)
    (hf : Measurable f) (hg : Measurable g) :
    cost μ o H s f g t = ∫⁻ z, ENNReal.ofReal (len z)
      ∂(part μ o H s f t).prod (part μ o H s g t) := by
  have hu := weightAt_meas o s t hf
  have hv := weightAt_meas o s t hg
  have hw : Measurable (fun z : ℝ × ℝ => weightAt o s t f z.1 * weightAt o s t g z.2) :=
    (hu.comp measurable_fst).mul (hv.comp measurable_snd)
  rw [part,part,prod_withDensity hu hv,
    lintegral_withDensity_eq_lintegral_mul _ hw len_measurable.ennreal_ofReal]
  rfl

theorem energy_eq_cost (hh : 0 ≤ H) (hb : HorizontalBound (centered μ o) H) (s : ℝ)
    (hf : Fraction μ f) (hg : Fraction μ g) :
    ∀ᵐ t : ℝ,energy (part μ o H s f t) (part μ o H s g t) = (cost μ o H s f g t).toReal := by
  filter_upwards [row_box hh hb s,part_le hh hb s hf,part_le hh hb s hg,
    part_finite hh hb s hf,part_finite hh hb s hg] with t h a b u v
  rw [cost_prod μ o H s t hf.measurable hg.measurable,energy_prod (h.mono a) (h.mono b)]
  exact integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => abs_nonneg _)
    len_measurable.aestronglyMeasurable

end LayerBridge

end Trace
end Directions
