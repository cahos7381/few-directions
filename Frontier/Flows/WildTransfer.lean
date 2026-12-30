/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.WildMaximal

/-!
# Passing a common limit through the truncations
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average

namespace Truncation
variable {X : Type*} {f : X → ℝ} {T S : X → X}


theorem transfer {a : ℕ → ℝ} {b : ℕ → ℕ → ℝ} {u : ℕ → ℝ}
    (hb : ∀ L, Tendsto (b L) atTop (𝓝 (u L)))
    (ha : ∀ ε : ℝ, 0 < ε → ∀ᶠ L in atTop, ∀ n, |a n - b L n| ≤ ε) :
    Tendsto a atTop (𝓝 (limsup u atTop)) := by
  have hc : CauchySeq u := by
    apply Metric.cauchySeq_iff.mpr
    intro ε he
    obtain ⟨K,hK⟩ := eventually_atTop.mp (ha (ε/3) (by positivity))
    refine ⟨K,fun L hL M hM => ?_⟩
    rw [Real.dist_eq]
    have h : |u L - u M| ≤ 2 * (ε/3) := by
      apply le_of_tendsto' ((hb L).sub (hb M)).abs
      intro n
      change |b L n - b M n| ≤ _
      have h1 := abs_le.mp (hK L hL n)
      have h2 := abs_le.mp (hK M hM n)
      rw [abs_le]
      constructor <;> linarith
    linarith
  obtain ⟨s,hs⟩ := cauchySeq_tendsto_of_complete hc
  rw [hs.limsup_eq]
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have he' : 0 < ε/3 := by positivity
  obtain ⟨L,hL,hLs⟩ := ((ha _ he').and (Metric.tendsto_nhds.mp hs _ he')).exists
  filter_upwards [Metric.tendsto_nhds.mp (hb L) _ he'] with n hn
  rw [Real.dist_eq] at hn hLs ⊢
  have h1 := abs_le.mp (hL n)
  rw [abs_lt] at hn hLs ⊢
  constructor <;> linarith

def velocity (T : X → X) (f : X → ℝ) (x : X) : ℝ :=
  limsup (fun L => upper T (keep f L) x) atTop

theorem fixed (T : X → X) (f : X → ℝ) (x : X) :
    velocity T f (T x) = velocity T f x := by
  unfold velocity
  simp only [upper_invariant (bound _ _) T x]

variable [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

theorem measurable_velocity (ht : Measurable T) (hm : Measurable f) :
    Measurable (velocity T f) :=
  Measurable.limsup (f := fun L => upper T (keep f L))
    (fun L => measurable_upper ht (measurable_keep hm L))

theorem averages (hT : MeasurePreserving T μ μ) (hm : Measurable f)
    (hi : Integrable f μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n => birkhoffAverage ℝ T f n x) atTop (𝓝 (velocity T f x)) := by
  filter_upwards [uniform hT hm hi, ae_all_iff.mpr fun L =>
    pointwise hT (measurable_keep hm L) (bound f L)] with x hu hb
  exact transfer (b := fun L n => birkhoffAverage ℝ T (keep f L) n x) hb hu

theorem backwards (hT : MeasurePreserving T μ μ) (hS : MeasurePreserving S μ μ)
    (hST : LeftInverse S T) (hTS : LeftInverse T S)
    (hm : Measurable f) (hi : Integrable f μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n => birkhoffAverage ℝ S f n x) atTop (𝓝 (velocity T f x)) := by
  filter_upwards [uniform hS hm hi, ae_all_iff.mpr fun L =>
    reverse hT hS hST hTS (measurable_keep hm L) (bound f L)] with x hu hb
  exact transfer (b := fun L n => birkhoffAverage ℝ S (keep f L) n x) hb hu

end Truncation

end Directions.BandGap.Lift.Rank.Wild
