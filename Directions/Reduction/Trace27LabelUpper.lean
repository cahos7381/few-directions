module

public import Directions.Reduction.Trace27ObservedMeasure
public import Directions.Reduction.BandGapAngularControl

/-!
# Compact slope arcs of a projective direction law
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

namespace SampleScreen

open Filter Wiring BandGap
open scoped Topology Classical ComplexConjugate

variable {P : Finset ℂ} {Q : ℕ → Finset ℂ} {Λ : Measure ℂ}
    {V : Set ℂ} {s w : ℝ}

def chartLaw (Λ : Measure ℂ) := Λ.map chart

instance chartLaw_finite [IsFiniteMeasure Λ] : IsFiniteMeasure (chartLaw Λ) := by
  unfold chartLaw
  infer_instance

theorem chart_meas : Measurable chart := by unfold chart; fun_prop

theorem chart_wrap (s : ℝ) : chart (wrap s) = s := by
  rw [wrap,chart_slope (by simp),axis_im,axis_re,div_one]

theorem wrap_cont : Continuous wrap := by
  unfold wrap code
  apply Continuous.div
  · unfold Directions.axis; fun_prop
  · unfold Directions.axis; fun_prop
  · intro x
    simpa using axis_ne x

theorem closed_arc (s w : ℝ) : IsClosed (wrap '' Icc (s-w) (s+w)) :=
  (isCompact_Icc.image wrap_cont).isClosed

theorem arc_mass [IsFiniteMeasure Λ] (s w : ℝ) :
    Λ.real (wrap '' Icc (s-w) (s+w)) ≤ (chartLaw Λ).real (Icc (s-w) (s+w)) := by
  unfold Measure.real chartLaw
  rw [Measure.map_apply chart_meas measurableSet_Icc]
  apply ENNReal.toReal_mono (measure_lt_top _ _).ne
  apply measure_mono
  rintro d ⟨x,hx,rfl⟩
  exact show chart (wrap x) ∈ _ from by rw [chart_wrap]; exact hx

theorem wrapped_mem (hp : Regular P) {t : ℝ} (ht : t ∈ slopeSet P) :
    wrap t ∈ codes P := by
  obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨x,hx,y,hy,he,rfl⟩ := mem_codes.mp hd
  have hu : (x-y).re ≠ 0 := sub_ne_zero.mpr (hp.re_ne hx hy he)
  rw [chart_slope hu,wrap_slope hu]
  exact code_sub_mem hx hy he

theorem finite_arc (hp : Regular P) (s w : ℝ) :
    (closedLabels P s w).card ≤
      ((codes P).filter fun d => d ∈ wrap '' Icc (s-w) (s+w)).card := by
  apply Finset.card_le_card_of_injOn wrap _ wrap_injective.injOn
  intro t ht
  obtain ⟨ht,hv⟩ := Finset.mem_filter.mp ht
  exact Finset.mem_filter.mpr ⟨wrapped_mem hp ht,t,hv,rfl⟩

theorem test_majorant (P : Finset ℂ) (hv : IsClosed V) (n : ℕ) :
    fraction ((codes P).filter fun d => d ∈ V).card P.card ≤
      Frost.average P.card (codes P) (outerTest hv n) := by
  unfold fraction Frost.average
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hu : ∀ z ∈ (codes P).filter (fun d => d ∈ V), outerTest hv n z = 1 := by
    intro z hz
    unfold outerTest
    rw [HasOuterApproxClosed.apprSeq_apply_eq_one hv n (Finset.mem_filter.mp hz).2]
    rfl
  have he := Finset.sum_congr (rfl : (codes P).filter (fun d => d ∈ V) = _) (g := fun _ => 1) hu
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at he
  rw [← he]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun d _ _ => ((outerTest_unit hv n).2 d).1)

theorem code_upper (h : DirectionLaw Q Λ) (hv : IsClosed V) :
    Upper (fun i => fraction ((codes (Q i)).filter fun d => d ∈ V).card
      (Q i).card) (Λ.real V) := by
  have := h.finite
  intro d hd
  obtain ⟨n,hn⟩ := ((outerTest_limit hv Λ).eventually_lt_const hd).exists
  filter_upwards [(h.weak _ (outerTest_unit hv n).1).eventually_lt_const hn] with i hi
  exact (test_majorant _ hv n).trans_lt hi

theorem label_upper (hg : ∀ i, Regular (Q i)) (h : DirectionLaw Q Λ) :
    LabelUpper Q (chartLaw Λ) := by
  have := h.finite
  intro s w _ d hd
  filter_upwards [code_upper h (closed_arc s w) d ((arc_mass s w).trans_lt hd)] with i hi
  exact (div_le_div_of_nonneg_right (by exact_mod_cast finite_arc (hg i) s w)
    (Nat.cast_nonneg _)).trans_lt hi

end SampleScreen

end Trace
end Directions
