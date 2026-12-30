/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.AxisMoving
public import Lift30.Flows.LawMean

/-!
# The empirical law on growing squares of ranks
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Average

open MeasureTheory Topology TopologicalSpace
variable {K : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

variable [Nonempty K] {Ω : Type*} {U V : Axis Ω} {f : Ω → K}

def atOffset (U V : Axis Ω) (ω : Ω) (w : Tail.Window) : Ω :=
  V.move w.2 (U.move w.1 ω)

theorem box_nonempty (n : ℕ) : (Tail.box n).Nonempty := by
  rw [← card_pos, Tail.size_box]
  positivity

def squareSample (U V : Axis Ω) (f : Ω → K) (ω : Ω) (n : ℕ) : ProbabilityMeasure K :=
  sample (Tail.box n) (box_nonempty n) (f ∘ atOffset U V ω)

omit [CompactSpace K] [Nonempty K] in
theorem integral_squareSample (U V : Axis Ω) (f : Ω → K) (ω : Ω) (n : ℕ)
    (g : K → ℝ) :
    (∫ x, g x ∂(squareSample U V f ω n : Measure K)) =
      U.avg (V.avg (g ∘ f) n) n ω := by
  rw [squareSample, integral_sample, Tail.size_box, Tail.box, sum_product]
  simp only [Axis.avg, Function.comp_apply, atOffset, Nat.cast_add,
    Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, ← mul_sum, ← mul_assoc, sq, mul_inv]

def squareLaw (U V : Axis Ω) (f : Ω → K) (ω : Ω) : ProbabilityMeasure K :=
  decode (fun j => upper U.pos (upper V.pos (denseSeq C(K, ℝ) j ∘ f)) ω)

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

omit [IsFiniteMeasure μ] in
theorem measurable_squareLaw (hU : U.Preserves μ) (hV : V.Preserves μ) (hf : Measurable f) :
    Measurable (squareLaw U V f) := by
  apply measurable_decode.comp
  exact Measurable.of_eval fun j => measurable_upper (hU 1).measurable
    (measurable_upper (hV 1).measurable ((denseSeq C(K, ℝ) j).continuous.measurable.comp hf))

theorem squareSample_limit (hU : U.Preserves μ) (hV : V.Preserves μ) (hf : Measurable f) :
    ∀ᵐ ω ∂μ, Tendsto (squareSample U V f ω) atTop (𝓝 (squareLaw U V f ω)) := by
  have h (j : ℕ) := square_limit hU hV ((denseSeq C(K, ℝ) j).continuous.measurable.comp hf)
    (fun ω => test_bound (denseSeq C(K, ℝ) j) (f ω))
  filter_upwards [ae_all_iff.mpr h] with ω hω
  apply tendsto_decode
  intro j
  simp only [moments, integral_squareSample]
  exact hω j

theorem square_empirical (hU : U.Preserves μ) (hV : V.Preserves μ) (hf : Measurable f) :
    ∀ᵐ ω ∂μ, ∀ g : C(K, ℝ), Tendsto (fun n => U.avg (V.avg (g ∘ f) n) n ω) atTop
      (𝓝 (∫ x, g x ∂(squareLaw U V f ω : Measure K))) := by
  filter_upwards [squareSample_limit hU hV hf] with ω hω
  intro g
  simpa only [integral_squareSample] using
    ProbabilityMeasure.tendsto_integral_of_compactSpace g hω

theorem square_mean (hU : U.Preserves μ) (hV : V.Preserves μ) (hf : Measurable f) :
    μ.bind (fun ω => (squareLaw U V f ω : Measure K)) = μ.map f := by
  refine mixture_of_tests (measurable_squareLaw hU hV hf) hf fun g => ?_
  have hb := fun w => test_bound g (f w)
  have hg := g.continuous.measurable.comp hf
  have hi := measurable_upper (hV 1).measurable hg
  have hc := abs_upper_le hb V.pos
  have he : (fun ω => ∫ x, g x ∂(squareLaw U V f ω : Measure K)) =ᵐ[μ]
      upper U.pos (upper V.pos (g ∘ f)) := by
    filter_upwards [square_empirical hU hV hf, square_limit hU hV hg hb] with x h₁ h₂
    exact tendsto_nhds_unique (h₁ g) h₂
  exact ⟨((integrable_upper (hU 1) hi hc).congr he.symm).aestronglyMeasurable,
    (integral_congr_ae he).trans
      ((integral_upper_eq (hU 1) hi hc).trans (integral_upper_eq (hV 1) hg hb))⟩

theorem square_ae (hU : U.Preserves μ) (hV : V.Preserves μ) (hf : Measurable f)
    {p : K → Prop} (h : ∀ᵐ x ∂μ.map f, p x) :
    ∀ᵐ ω ∂μ, ∀ᵐ x ∂(squareLaw U V f ω : Measure K), p x := by
  have hl : Measurable (fun ω => (squareLaw U V f ω : Measure K)) :=
    measurable_subtypeVal.comp (measurable_squareLaw hU hV hf)
  rw [← square_mean hU hV hf] at h
  exact Measure.ae_ae_of_ae_bind hl.aemeasurable h

end Directions.BandGap.Lift.Average
