module

public import Directions.Reduction.Mantle27Projection
public import Directions.Occupancy.Basic

/-!
# First variation with a density cap and stability under symmetric smoothing
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Filter MeasureTheory Set Mantle
open scoped Classical Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ ν σ : Measure Ω}
    {u g ρ : Ω → ℝ} {c : ℝ}
variable [SFinite μ] {ι : Type*} {l : Filter ι} [l.NeBot]
    {F : ι → Ω → Ω → ℝ} {w : ι → Ω → ℝ} {a R : ℝ}
variable {f r v : Ω → ℝ} {K : Ω → Ω → ℝ} {B : ℝ}
variable [IsFiniteMeasure ν]

theorem jamison_optimum_saturated (ik : Integrable (Function.uncurry K) (ν.prod ν))
    (hs : ∀ x y, K x y = K y x) (iv : Integrable v ν)
    (hf : Fraction ν f)
    (hmax : ∀ d : Ω → ℝ, Transfer ν f (fun x => 1-f x) d →
      objective ν K v (fun x => f x + d x) ≤ objective ν K v f)
    (he : marginal ν K v f =ᵐ[ν] u) (hu : Measurable u)
    (hb : ∀ᵐ x ∂ν, ‖u x‖ ≤ B)
    (hz : ∀ c, Threshold ν f (fun x => 1-f x) u c →
      ∀ᵐ x ∂ν, u x = c → f x = 1) :
    ∃ c : ℝ, f =ᵐ[ν] {x | c ≤ u x}.indicator (fun _ => 1) :=
  optimum_saturated ik hs iv hf hmax he hu hb hz

theorem jamison_optimum_variation [IsFiniteMeasure σ]
    (ik : Integrable (Function.uncurry K) (ν.prod ν))
    (hs : ∀ x y, K x y = K y x) (iv : Integrable v ν)
    (hf : Fraction ν f) (hr : Fraction ν r)
    (hmax : ∀ d : Ω → ℝ, Transfer ν f (fun x => 1-f x) d →
      objective ν K v (fun x => f x + d x) ≤ objective ν K v f)
    (he : marginal ν K v f =ᵐ[ν] u) (hu : Measurable u)
    (hb : ∀ᵐ x ∂ν, ‖u x‖ ≤ B)
    (hρ : Measurable ρ) (hn : 0 ≤ᵐ[μ] ρ)
    (hν : ν = μ.withDensity (fun x => ENNReal.ofReal (ρ x)) + σ)
    (ha : 0 ≤ a)
    (hrec : Recovery μ u (fun x => (f x - r x) * ρ x) l F w a R) :
    a * (∫ x, |f x - r x| ∂ν) ≤ R + a * σ.real univ :=
  optimum_variation_bound ik hs iv hf hr hmax he hu hb hρ hn hν ha hrec

end Directions
