module

public import Directions.Rigidity.Mantle27Negative

/-!
# Propagation of equality through every tensor degree
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {u : X → ℂ} {d : X → ℝ}

def GramZero (μ : Measure X) (u : X → ℂ) (d : X → ℝ) : Prop :=
  ∀ n, interact μ (chordPow u n) d d = 0

theorem logDistance_gramZero (hu : Measurable u)
    (hn : ∀ᵐ p ∂μ.prod μ, u p.1 ≠ u p.2) (hg : Integrable (sphereGauge u) μ)
    (hi : Integrable (Function.uncurry (logDistance u)) (μ.prod μ))
    (hd : Box μ d) (h₀ : (∫ x, d x ∂μ) = 0) (hz : interact μ (logDistance u) d d = 0) :
    GramZero μ u d := by
  intro n
  cases n with
  | zero => simp [chordPow_zero,h₀]
  | succ n =>
    have ht := logDistance_series hu hn hg hi hd h₀
    rw [hz,mul_zero] at ht
    have h : interact μ (chordPow u (n+1)) d d / ((n:ℝ)+1) ≤ 0 := by
      apply ge_of_tendsto ht
      filter_upwards [eventually_gt_atTop n] with m hm
      exact Finset.single_le_sum (f := fun i => interact μ (chordPow u (i+1)) d d / ((i:ℝ)+1))
        (fun i _ => div_nonneg (chordPow_nonneg hu hd _) (by positivity)) (Finset.mem_range.mpr hm)
    rw [div_le_iff₀ (by positivity),zero_mul] at h
    exact le_antisymm h (chordPow_nonneg hu hd _)

theorem GramZero.mass (h : GramZero μ u d) : (∫ x, d x ∂μ) = 0 := by
  have he := h 0
  rw [chordPow_zero] at he
  exact sq_eq_zero_iff.mp he

theorem GramZero.feature (h : GramZero μ u d) (hu : Measurable u) (hd : Box μ d)
    (j : Fin 6) : GramZero μ u (featureMul u d j) := by
  intro n
  have he := h (n+1)
  rw [chordPow_next hu hd] at he
  refine le_antisymm ?_ (chordPow_nonneg hu (hd.feature hu j) n)
  apply le_trans _ he.le
  exact Finset.single_le_sum
    (f := fun k => interact μ (chordPow u n) (featureMul u d k) (featureMul u d k))
    (fun k _ => chordPow_nonneg hu (hd.feature hu k) n) (Finset.mem_univ j)

end Directions.Mantle
