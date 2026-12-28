module

public import Directions.Reduction.Trace27Compact

/-!
# Separated rational half-lines determine a scalar multiple
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

open Filter
open scoped Topology

variable {μ γ : Measure ℝ} {μs : ℕ → Measure ℝ} {R : ℝ}

/-- A rational pair of cut locations with a strict horizontal gap. -/
abbrev CutPair := {z : ℚ × ℚ // z.1 < z.2}

def lo (p : CutPair) : ℝ := p.val.1
def hi (p : CutPair) : ℝ := p.val.2

theorem cut_gap (p : CutPair) : lo p < hi p := by
  unfold lo hi
  exact_mod_cast p.property

def leftMass (p : CutPair) (μ : Measure ℝ) : ℝ := lineCDF μ (lo p)
def rightMass (p : CutPair) (μ : Measure ℝ) : ℝ := μ.real (Ioi (hi p))
def pairMass (p : CutPair) (μ : Measure ℝ) : ℝ := leftMass p μ * rightMass p μ

def imbalance (γ : Measure ℝ) (p : CutPair) (μ : Measure ℝ) : ℝ :=
  rightMass p γ * leftMass p μ - leftMass p γ * rightMass p μ

theorem leftMass_nn (p : CutPair) (μ : Measure ℝ) : 0 ≤ leftMass p μ := measureReal_nonneg
theorem rightMass_nn (p : CutPair) (μ : Measure ℝ) : 0 ≤ rightMass p μ := measureReal_nonneg

theorem leftMass_le (p : CutPair) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    leftMass p μ ≤ mass μ := (lineCDF_bounds _ _).2

theorem rightMass_le (p : CutPair) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    rightMass p μ ≤ mass μ := measureReal_mono (subset_univ _)

theorem pairMass_pos {p : CutPair} (h : 0 < pairMass p μ) :
    0 < leftMass p μ ∧ 0 < rightMass p μ :=
  ⟨pos_of_mul_pos_left h (rightMass_nn _ _), pos_of_mul_pos_right h (leftMass_nn _ _)⟩

theorem pair_anchor [IsFiniteMeasure γ] [NullSingletonClass γ] (hm : 0 < mass γ)
    (hbal : mass (γ.restrict (Ioi 0)) = mass (γ.restrict (Iio 0))) :
    ∃ p : CutPair, 0 < pairMass p γ := by
  have htot := congrArg mass (split_at_zero γ)
  rw [mass_add, ← hbal] at htot
  have hpos : 0 < mass (γ.restrict (Ioi 0)) := by linarith
  have hpos' : 0 < γ.real (Ioi 0) := by
    rw [mass, measureReal_restrict_apply_univ] at hpos
    exact hpos
  have hleft : 0 < lineCDF γ 0 := by
    rw [hbal, mass, measureReal_restrict_apply_univ, measureReal_congr Iio_ae_eq_Iic] at hpos
    exact hpos
  rw [upper_tail_eq] at hpos'
  obtain ⟨q, hq, ht⟩ := rational_above (show (0 : ℝ) < 1 by norm_num)
  have hc := ((lineCDF_cont γ).tendsto 0).comp ht
  obtain ⟨j, hj⟩ := ((hc.const_sub (mass γ)).eventually (eventually_gt_nhds hpos')).exists
  let p : CutPair := ⟨(0, q j), by exact_mod_cast (hq j).1⟩
  refine ⟨p, mul_pos ?_ ?_⟩
  · simpa only [leftMass, lo, p, Rat.cast_zero] using hleft
  · rw [rightMass, upper_tail_eq]
    exact hj

theorem pair_tendsto [IsFiniteMeasure μ] [∀ j, IsFiniteMeasure (μs j)]
    (h : WeakCDF μs μ) (hB : InBox μ R) (hb : ∀ j, InBox (μs j) R) (p : CutPair) :
    Tendsto (fun j => pairMass p (μs j)) atTop (𝓝 (pairMass p μ)) := by
  simp only [pairMass, leftMass, rightMass, upper_tail_eq]
  exact (h _).mul ((h.total hB hb).sub (h _))

theorem imbalance_tendsto [IsFiniteMeasure μ] [∀ j, IsFiniteMeasure (μs j)]
    (h : WeakCDF μs μ) (hB : InBox μ R) (hb : ∀ j, InBox (μs j) R)
    (γ : Measure ℝ) (p : CutPair) :
    Tendsto (fun j => imbalance γ p (μs j)) atTop (𝓝 (imbalance γ p μ)) := by
  unfold imbalance
  have ht : Tendsto (fun j => rightMass p (μs j)) atTop (𝓝 (rightMass p μ)) := by
    simp only [rightMass, upper_tail_eq]
    exact (h.total hB hb).sub (h _)
  exact ((h (lo p)).const_mul _).sub (ht.const_mul _)

theorem imbalance_zero_cdf [IsFiniteMeasure γ] [NullSingletonClass γ]
    [IsFiniteMeasure μ] [NullSingletonClass μ]
    (h : ∀ p : CutPair, imbalance γ p μ = 0) (q : ℚ) :
    lineCDF μ q * mass γ = mass μ * lineCDF γ q := by
  obtain ⟨w, hw, ht⟩ := rational_above (show (q : ℝ) < q+1 by linarith)
  have hc (ν : Measure ℝ) [IsFiniteMeasure ν] [NullSingletonClass ν] :
      Tendsto (fun j => mass ν - lineCDF ν (w j : ℝ)) atTop (𝓝 (mass ν - lineCDF ν q)) :=
    (((lineCDF_cont ν).tendsto q).comp ht).const_sub _
  have he := ((hc γ).mul_const (lineCDF μ q)).sub ((hc μ).const_mul (lineCDF γ q))
  have hz : (mass γ - lineCDF γ q) * lineCDF μ q -
      lineCDF γ q * (mass μ - lineCDF μ q) = 0 := by
    apply tendsto_nhds_unique he
    apply EventuallyEq.tendsto
    apply Eventually.of_forall
    intro j
    let p : CutPair := ⟨(q, w j), by exact_mod_cast (hw j).1⟩
    have h' := h p
    simp only [imbalance, rightMass, upper_tail_eq] at h'
    exact h'
  linarith

theorem scalar_of_imbalances [IsFiniteMeasure γ] [NullSingletonClass γ]
    [IsFiniteMeasure μ] [NullSingletonClass μ] (hm : 0 < mass γ)
    (h : ∀ p : CutPair, imbalance γ p μ = 0) :
    ∃ a : NNReal, μ = a • γ := by
  let a : NNReal := ⟨mass μ / mass γ, div_nonneg (mass_pos μ) hm.le⟩
  refine ⟨a, ext_rational ?_⟩
  intro q
  rw [measureReal_nnreal_smul_apply, show (a : ℝ) = mass μ / mass γ from rfl]
  change lineCDF μ q = mass μ / mass γ * lineCDF γ q
  field_simp
  exact imbalance_zero_cdf h q

theorem pairMass_smul (p : CutPair) (a : NNReal) (γ : Measure ℝ) :
    pairMass p (a • γ) = (a : ℝ)^2 * pairMass p γ := by
  simp only [pairMass, leftMass, rightMass, lineCDF, measureReal_nnreal_smul_apply]
  ring

theorem scalar_large [IsFiniteMeasure γ] [NullSingletonClass γ]
    [IsFiniteMeasure μ] [NullSingletonClass μ] (hm : 0 < mass γ)
    (h : ∀ p : CutPair, imbalance γ p μ = 0) {w : CutPair}
    (hw : 0 < pairMass w γ) (hg : pairMass w γ ≤ pairMass w μ) :
    ∃ a : NNReal, 1 ≤ (a : ℝ) ∧ μ = a • γ := by
  obtain ⟨a, he⟩ := scalar_of_imbalances hm h
  rw [he, pairMass_smul] at hg
  have ha : 1 ≤ (a : ℝ)^2 :=
    le_of_mul_le_mul_right ((one_mul _).trans_le hg) hw
  exact ⟨a, by nlinarith [a.coe_nonneg], he⟩

end Trace
end Directions
