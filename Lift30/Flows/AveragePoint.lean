/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.AverageUpper

/-!
# Pointwise averages in both directions of a stationary process
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Average

open MeasureTheory Topology
variable {X : Type*} [MeasurableSpace X] {T S : X → X} {f : X → ℝ} {C : ℝ}
  {μ : Measure X} [IsFiniteMeasure μ]

theorem pointwise (hT : MeasurePreserving T μ μ) (hm : Measurable f)
    (hf : ∀ x, |f x| ≤ C) :
    ∀ᵐ x ∂μ, Tendsto (fun n => birkhoffAverage ℝ T f n x) atTop (𝓝 (upper T f x)) := by
  have hg : ∀ y, |(-f) y| ≤ C := by simpa using hf
  have hi := integrable_upper hT hm hf
  have hj := integrable_upper hT hm.neg hg
  have h : ∀ᵐ x ∂μ, upper T f x + upper T (-f) x = 0 := by
    apply (integral_eq_zero_iff_of_nonneg
      (f := fun x => upper T f x + upper T (-f) x) (upper_neg_ge hf T) (hi.add hj)).mp
    rw [integral_add hi hj, integral_upper_eq hT hm hf, integral_upper_eq hT hm.neg hg]
    simp only [Pi.neg_apply, integral_neg, add_neg_cancel]
  filter_upwards [h] with x hx
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun b hb =>
    eventually_lt_of_limsup_lt hb (bounded_above hf T x)⟩
  have h' : upper T (-f) x < -a := by linarith
  simpa [birkhoffAverage_neg] using eventually_lt_of_limsup_lt h' (bounded_above hg T x)

omit [IsFiniteMeasure μ] in
theorem restrict_invariant {s : Set X} (hT : MeasurePreserving T μ μ)
    (hm : MeasurableSet s) (h : ∀ x, T x ∈ s ↔ x ∈ s) :
    MeasurePreserving T (μ.restrict s) (μ.restrict s) := by
  have he : T ⁻¹' s = s := Set.ext h
  simpa only [he] using hT.restrict_preimage hm

theorem reverse_le (hT : MeasurePreserving T μ μ) (hS : MeasurePreserving S μ μ)
    (hST : Function.LeftInverse S T) (hTS : Function.LeftInverse T S)
    (hm : Measurable f) (hf : ∀ x, |f x| ≤ C) :
    ∀ᵐ x ∂μ, upper T f x ≤ upper S f x := by
  let s := {x | upper S f x < upper T f x}
  have hs : MeasurableSet s := measurableSet_lt
    (measurable_upper hS.measurable hm) (measurable_upper hT.measurable hm)
  have ht := restrict_invariant hT hs (fun x => by
    have eqn := upper_invariant hf S (T x)
    rw [hST x] at eqn
    simp only [s, Set.mem_ofPred_eq, upper_invariant hf T x, ← eqn])
  have hu := restrict_invariant hS hs (fun x => by
    have eqn := upper_invariant hf T (S x)
    rw [hTS x] at eqn
    simp only [s, Set.mem_ofPred_eq, upper_invariant hf S x, ← eqn])
  have hi := integrable_upper ht hm hf
  have hj := integrable_upper hu hm hf
  have hn : (0 : X → ℝ) ≤ᵐ[μ.restrict s] upper T f - upper S f := by
    filter_upwards [ae_restrict_mem hs] with x hx
    exact sub_nonneg.mpr (le_of_lt hx)
  have he : upper T f - upper S f =ᵐ[μ.restrict s] 0 := by
    apply (integral_eq_zero_iff_of_nonneg_ae hn (hi.sub hj)).mp
    simp only [Pi.sub_apply]
    rw [integral_sub hi hj, integral_upper_eq ht hm hf, integral_upper_eq hu hm hf, sub_self]
  filter_upwards [(ae_restrict_iff' hs).mp he] with x hx
  by_contra! h
  exact (ne_of_gt (sub_pos.mpr h)) (hx h)

theorem reverse (hT : MeasurePreserving T μ μ) (hS : MeasurePreserving S μ μ)
    (hST : Function.LeftInverse S T) (hTS : Function.LeftInverse T S)
    (hm : Measurable f) (hf : ∀ x, |f x| ≤ C) :
    ∀ᵐ x ∂μ, Tendsto (fun n => birkhoffAverage ℝ S f n x) atTop (𝓝 (upper T f x)) := by
  filter_upwards [pointwise hS hm hf, reverse_le hT hS hST hTS hm hf,
    reverse_le hS hT hTS hST hm hf] with x hx ha hb
  rwa [le_antisymm ha hb]

theorem positive (hT : MeasurePreserving T μ μ) (hm : Measurable f)
    (hf : ∀ x, |f x| ≤ C) (h : ∀ x, 0 ≤ f x) :
    ∀ᵐ x ∂μ, 0 < f x → 0 < upper T f x := by
  let s := {x | upper T f x ≤ 0}
  have hs : MeasurableSet s := measurableSet_le (measurable_upper hT.measurable hm)
    measurable_const
  have ht := restrict_invariant hT hs (fun x => by
    simp only [s, Set.mem_ofPred_eq, upper_invariant hf T x])
  have he : f =ᵐ[μ.restrict s] 0 := by
    apply (integral_eq_zero_iff_of_nonneg h (integrable_of_bound hm hf)).mp
    apply le_antisymm _ (integral_nonneg h)
    rw [← integral_upper_eq ht hm hf]
    exact integral_nonpos_of_ae (ae_restrict_mem hs)
  filter_upwards [(ae_restrict_iff' hs).mp he] with x hx
  intro hp
  exact lt_of_not_ge fun h' => (ne_of_gt hp) (hx h')

end Directions.BandGap.Lift.Average
