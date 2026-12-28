module

public import Directions.Rigidity.Trace27RowMeasure

/-!
# Simultaneous equality with the angular row pairing for all Borel fractions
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

variable {η : Measure (ℂ × ℂ)} [IsFiniteMeasure η]

def weightedFirst (η : Measure (ℂ × ℂ)) (g : ℂ → ℝ) :=
  (η.withDensity (fun z => ENNReal.ofReal (g z.2))).map Prod.fst

theorem projection_rowMeasure (hd : AngularData μ s C 𝒜 R) (he : Marked μ C R η)
    (hg : Fraction μ g) : weightedFirst η g = rowMeasure μ C R g := by
  have := rowMeasure_finite hd hg
  symm
  apply masks_ext
  intro S hS
  have hm := mask_meas hS
  rw [rowMeasure_apply hd hg hm,hd.symmetric hg (fraction_mark hm),
    ← rowMeasure_integral hd (fraction_mark hm) hg,← marked_rowMeasure hd he hS,readSnd,
    lintegral_map hg.measurable.ennreal_ofReal measurable_snd,weightedFirst,
    Measure.map_apply measurable_fst hm,withDensity_apply _ (measurable_fst hm)]

def Corresponds (μ : Measure ℂ) (C : ℝ) (R : (ℂ → ℝ) → ℂ → ℝ)
    (η : Measure (ℂ × ℂ)) : Prop :=
  ∀ f g, Fraction μ f → Fraction μ g →
    (∫⁻ z, ENNReal.ofReal (f z.1) * ENNReal.ofReal (g z.2) ∂η) =
      ENNReal.ofReal (rowPair μ C R f g)

theorem corresponds (hd : AngularData μ s C 𝒜 R)
    (he : Marked μ C R η) : Corresponds μ C R η := by
  intro f g hf hg
  have hm : Measurable (fun z : ℂ × ℂ => ENNReal.ofReal (g z.2)) :=
    hg.measurable.ennreal_ofReal.comp measurable_snd
  have hn : Measurable (fun z : ℂ × ℂ => ENNReal.ofReal (f z.1)) :=
    hf.measurable.ennreal_ofReal.comp measurable_fst
  rw [hd.symmetric hf hg,← rowMeasure_integral hd hg hf,← projection_rowMeasure hd he hg,
    weightedFirst,lintegral_map hf.measurable.ennreal_ofReal measurable_fst,
    lintegral_withDensity_eq_lintegral_mul _ hm hn]
  exact lintegral_congr (fun _ => mul_comm _ _)

theorem corresponds_ae [IsFiniteMeasure σ] (hr : 0 ≤ H)
    (hp : HorizontalBound (centered μ o) H) (ho : ObservationBound (centered μ o) σ) :
    ∀ᵐ s,∀ {C 𝒜 R},AngularData μ s C 𝒜 R → Corresponds μ C R (edgeAt μ o H s) := by
  filter_upwards [edgeAt_finite hr hp ho,marked_ae hr hp ho] with s hi hm C 𝒜 R hd
  exact corresponds hd (hm hd)

def weightAt (o : ℂ) (s t : ℝ) (f : ℂ → ℝ) (x : ℝ) :=
  ENNReal.ofReal (f (point o s t x))

def cost (μ : Measure ℂ) [IsFiniteMeasure μ] (o : ℂ) (H s : ℝ) (f g : ℂ → ℝ) (t : ℝ) :=
  ∫⁻ z, weightAt o s t f z.1 * weightAt o s t g z.2 * ENNReal.ofReal (len z)
    ∂(row μ o H s t).prod (row μ o H s t)

theorem cost_integral (he : Corresponds μ C R (edgeAt μ o H s))
    (hf : Fraction μ f) (hg : Fraction μ g) :
    (∫⁻ t, cost μ o H s f g t) = ENNReal.ofReal (rowPair μ C R f g) := by
  rw [← he f g hf hg]
  exact (edgeAt_integral μ o H s
    ((hf.measurable.ennreal_ofReal.comp measurable_fst).mul
      (hg.measurable.ennreal_ofReal.comp measurable_snd))).symm

theorem cost_meas (μ : Measure ℂ) [IsFiniteMeasure μ] (o : ℂ) (H s : ℝ)
    (hf : Measurable f) (hg : Measurable g) :
    Measurable (cost μ o H s f g) := by
  have hj : Measurable (fun v : Triple => ENNReal.ofReal (len v.2)) := by unfold len; fun_prop
  exact variable_integral_meas (measurable_square (row_meas μ o H s))
    (((hf.ennreal_ofReal.comp (measurable_fst.comp (recover_meas o s))).mul
      (hg.ennreal_ofReal.comp (measurable_snd.comp (recover_meas o s)))).mul hj)

end LayerBridge

end Trace
end Directions
