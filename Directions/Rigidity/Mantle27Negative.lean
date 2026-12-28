module

public import Directions.Rigidity.Mantle27ChordSeries

/-!
# Conditional negative definiteness of planar logarithmic distance
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {u : X → ℂ} {d : X → ℝ}

def logDistance (u : X → ℂ) (x y : X) := Real.log ‖u x-u y‖

def sphereGauge (u : X → ℂ) (x : X) := Real.log (1+‖u x‖^2)

omit [MeasurableSpace X] in
theorem chordLog_eq {x y : X} (h : u x ≠ u y) :
    chordLog u x y = sphereGauge u x + sphereGauge u y - 2 * logDistance u x y := by
  have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
  unfold chordLog chord sphereGauge logDistance
  rw [sub_sub_cancel,Real.log_div (by positivity) (by positivity),Real.log_pow,
    Real.log_mul (by positivity) (by positivity),Nat.cast_ofNat]
  ring

theorem chordLog_integrable (hn : ∀ᵐ p ∂μ.prod μ, u p.1 ≠ u p.2)
    (hg : Integrable (sphereGauge u) μ)
    (hi : Integrable (Function.uncurry (logDistance u)) (μ.prod μ)) :
    Integrable (Function.uncurry (chordLog u)) (μ.prod μ) := by
  apply (((hg.comp_fst μ).add (hg.comp_snd μ)).sub (hi.const_mul 2)).congr
  exact hn.mono fun _ hp => (chordLog_eq hp).symm

theorem chordLog_interact (hn : ∀ᵐ p ∂μ.prod μ, u p.1 ≠ u p.2)
    (hg : Integrable (sphereGauge u) μ)
    (hi : Integrable (Function.uncurry (logDistance u)) (μ.prod μ))
    (hd : Box μ d) (h₀ : (∫ x, d x ∂μ) = 0) :
    interact μ (chordLog u) d d = -2 * interact μ (logDistance u) d d := by
  let v := fun x => sphereGauge u x * d x
  have hv : Integrable v μ := hd.integrable_prod hg
  have id : Integrable d μ := Integrable.of_bound hd.measurable.aestronglyMeasurable 1 hd.bound
  have he : pair (chordLog u) d d =ᵐ[μ.prod μ] fun p =>
      (v p.1 * d p.2 + d p.1 * v p.2) - 2 * pair (logDistance u) d d p := by
    filter_upwards [hn] with p hp
    simp only [pair,v,chordLog_eq hp]
    ring
  rw [interact,integral_congr_ae he,
    integral_sub ((hv.mul_prod id).fun_add (id.mul_prod hv)) ((integrable_pair hi hd hd).const_mul 2),
    integral_add (hv.mul_prod id) (id.mul_prod hv),integral_prod_mul,integral_prod_mul,
    integral_const_mul,h₀,zero_mul,mul_zero,zero_add,zero_sub,neg_mul]
  rfl

theorem logDistance_series (hu : Measurable u)
    (hn : ∀ᵐ p ∂μ.prod μ, u p.1 ≠ u p.2) (hg : Integrable (sphereGauge u) μ)
    (hi : Integrable (Function.uncurry (logDistance u)) (μ.prod μ))
    (hd : Box μ d) (h₀ : (∫ x, d x ∂μ) = 0) :
    Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, interact μ (chordPow u (i+1)) d d / ((i:ℝ)+1))
      atTop (𝓝 (-2 * interact μ (logDistance u) d d)) := by
  rw [← chordLog_interact hn hg hi hd h₀]
  exact chord_integral_series hu hd hn (chordLog_integrable hn hg hi)

theorem logDistance_negative (hu : Measurable u)
    (hn : ∀ᵐ p ∂μ.prod μ, u p.1 ≠ u p.2) (hg : Integrable (sphereGauge u) μ)
    (hi : Integrable (Function.uncurry (logDistance u)) (μ.prod μ)) :
    CondNegative μ (logDistance u) := by
  intro d hd h₀
  have h : 0 ≤ -2 * interact μ (logDistance u) d d :=
    ge_of_tendsto (logDistance_series hu hn hg hi hd h₀) (Eventually.of_forall fun _ =>
      Finset.sum_nonneg fun _ _ => div_nonneg (chordPow_nonneg hu hd _) (by positivity))
  linarith only [h]

end Directions.Mantle
