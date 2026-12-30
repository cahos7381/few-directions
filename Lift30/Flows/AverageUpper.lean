/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.AverageBound

/-!
# The maximal ergodic inequality bounds the integral of the upper limit
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Average

open MeasureTheory Topology
variable {X : Type*} {T : X → X} {f : X → ℝ} {C : ℝ}

theorem upper_sub_pos (hf : ∀ x, |f x| ≤ C) (T : X → X)
    {δ : ℝ} (hδ : 0 < δ) (x : X) :
    0 < birkhoffSumSup T (f - fun y => upper T f y - δ) x := by
  have h := frequently_lt_of_lt_limsup (bounded_below hf T x).isCoboundedUnder_le
    (sub_lt_self (upper T f x) hδ)
  obtain ⟨n, hn, hn'⟩ := (h.and_eventually (eventually_gt_atTop 0)).exists
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn'
  rw [birkhoffAverage, smul_eq_mul, lt_inv_mul_iff₀ hn0] at hn
  rw [birkhoffSumSup, lt_iSup_iff]
  refine ⟨n, EReal.coe_pos.mpr ?_⟩
  rw [birkhoffSum_sub_apply, sub_pos]
  simpa [birkhoffSum, upper_iterate hf, mul_sub] using hn

variable [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

theorem integrable_upper (hT : MeasurePreserving T μ μ) (hm : Measurable f)
    (hf : ∀ x, |f x| ≤ C) : Integrable (upper T f) μ :=
  integrable_of_bound (measurable_upper hT.measurable hm) (abs_upper_le hf T)

theorem integral_upper_le (hT : MeasurePreserving T μ μ) (hm : Measurable f)
    (hf : ∀ x, |f x| ≤ C) :
    (∫ x, upper T f x ∂μ) ≤ ∫ x, f x ∂μ := by
  have hi : Integrable f μ := integrable_of_bound hm hf
  have hu := integrable_upper hT hm hf
  have step (δ : ℝ) (hδ : 0 < δ) :
      (∫ x, upper T f x ∂μ) ≤ (∫ x, f x ∂μ) + μ.real Set.univ * δ := by
    have hi' := hu.sub (integrable_const δ)
    have h := setIntegral_birkhoffSumSup_nonneg μ hT (hi.sub hi')
    have hg : {x | 0 < birkhoffSumSup T (f - (upper T f - fun _ => δ)) x} = Set.univ :=
      Set.eq_univ_of_forall (upper_sub_pos hf T hδ)
    rw [hg, Measure.restrict_univ] at h
    simp only [Pi.sub_apply] at h
    rw [integral_sub hi (show Integrable (fun x => upper T f x - δ) μ from hi'), integral_sub hu (integrable_const δ), integral_const, smul_eq_mul] at h
    linarith
  apply le_of_forall_pos_le_add
  intro ε hε
  have hμ : 0 ≤ μ.real Set.univ := measureReal_nonneg
  have hpos : 0 < μ.real Set.univ + 1 := by linarith
  refine (step (ε / (μ.real Set.univ + 1)) (div_pos hε hpos)).trans
    (add_le_add le_rfl ?_)
  rw [← mul_div_assoc, div_le_iff₀ hpos]
  linarith

omit [MeasurableSpace X] in
theorem upper_neg_ge (hf : ∀ x, |f x| ≤ C) (T : X → X) (x : X) :
    0 ≤ upper T f x + upper T (-f) x := by
  have hg : ∀ y, |(-f) y| ≤ C := by simpa using hf
  by_contra! h
  let b := (upper T f x - upper T (-f) x) / 2
  have hp := eventually_lt_of_limsup_lt (show upper T f x < b by unfold b; linarith)
    (bounded_above hf T x)
  have hq := eventually_lt_of_limsup_lt (show upper T (-f) x < -b by unfold b; linarith)
    (bounded_above hg T x)
  obtain ⟨n, hn, hn'⟩ := (hp.and hq).exists
  simp only [birkhoffAverage_neg, Pi.neg_apply] at hn'
  linarith

theorem integral_upper_eq (hT : MeasurePreserving T μ μ) (hm : Measurable f)
    (hf : ∀ x, |f x| ≤ C) :
    (∫ x, upper T f x ∂μ) = ∫ x, f x ∂μ := by
  have hg : ∀ y, |(-f) y| ≤ C := by simpa using hf
  have hi := integrable_upper hT hm hf
  have hj := integrable_upper hT hm.neg hg
  have h : 0 ≤ ∫ x, upper T f x + upper T (-f) x ∂μ :=
    integral_nonneg (upper_neg_ge hf T)
  rw [integral_add hi hj] at h
  have hneg := integral_upper_le hT hm.neg hg
  simp only [Pi.neg_apply, integral_neg] at hneg
  exact le_antisymm (integral_upper_le hT hm hf) (by linarith)

end Directions.BandGap.Lift.Average
