module

public import Directions.Rigidity.Mantle27Gram

/-!
# Monotone partial sums for the singular chord logarithm
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {u : X → ℂ} {d : X → ℝ}

def chordLog (u : X → ℂ) (x y : X) := -Real.log (1-chord (u x) (u y))

theorem chord_series {x y : ℂ} (h : x ≠ y) :
    HasSum (fun n : ℕ => chord x y ^ (n+1) / ((n:ℝ)+1)) (-Real.log (1-chord x y)) :=
  Real.hasSum_pow_div_log_of_abs_lt_one ((abs_of_nonneg (chord_nonneg x y)).trans_lt (chord_lt h))

theorem chord_partial_bound {x y : ℂ} (h : x ≠ y) (a b : ℝ) (n : ℕ) :
    ‖∑ i ∈ Finset.range n, chord x y ^ (i+1) * b * a / ((i:ℝ)+1)‖ ≤
      ‖-Real.log (1-chord x y) * b * a‖ := by
  have ht := chord_series h
  have hp (i : ℕ) : 0 ≤ chord x y ^ (i+1) / ((i:ℝ)+1) :=
    div_nonneg (pow_nonneg (chord_nonneg _ _) _) (by positivity)
  have hu : (∑ i ∈ Finset.range n, chord x y ^ (i+1) / ((i:ℝ)+1)) ≤ -Real.log (1-chord x y) :=
    (ht.summable.sum_le_tsum _ (fun i _ => hp i)).trans_eq ht.tsum_eq
  have he : (∑ i ∈ Finset.range n, chord x y ^ (i+1) * b * a / ((i:ℝ)+1)) =
      (∑ i ∈ Finset.range n, chord x y ^ (i+1) / ((i:ℝ)+1)) * b * a := by
    simp only [Finset.sum_mul,div_mul_eq_mul_div]
  rw [he,norm_mul,norm_mul,norm_mul,norm_mul,Real.norm_eq_abs,
    abs_of_nonneg (Finset.sum_nonneg fun i _ => hp i)]
  gcongr
  exact hu.trans (le_abs_self _)

theorem chord_partial_limit {x y : ℂ} (h : x ≠ y) (a b : ℝ) :
    Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, chord x y ^ (i+1) * b * a / ((i:ℝ)+1))
      atTop (𝓝 (-Real.log (1-chord x y) * b * a)) := by
  simpa only [Finset.sum_mul,div_mul_eq_mul_div] using
    (((chord_series h).tendsto_sum_nat.mul_const b).mul_const a)

theorem chord_integral_series (hu : Measurable u) (hd : Box μ d)
    (hn : ∀ᵐ p ∂μ.prod μ, u p.1 ≠ u p.2)
    (hi : Integrable (Function.uncurry (chordLog u)) (μ.prod μ)) :
    Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, interact μ (chordPow u (i+1)) d d / ((i:ℝ)+1))
      atTop (𝓝 (interact μ (chordLog u) d d)) := by
  let t := fun (i : ℕ) (p : X × X) => pair (chordPow u (i+1)) d d p / ((i:ℝ)+1)
  have hv (i : ℕ) : Integrable (t i) (μ.prod μ) :=
    (integrable_pair (chordPow_integrable hu _) hd hd).div_const _
  have ht := integrable_pair hi hd hd
  have hl : Tendsto (fun n : ℕ => ∫ p, ∑ i ∈ Finset.range n, t i p ∂μ.prod μ)
      atTop (𝓝 (interact μ (chordLog u) d d)) := by
    apply tendsto_integral_of_dominated_convergence _ _ ht.norm
    · exact fun n => hn.mono fun _ hp => chord_partial_bound hp _ _ n
    · exact hn.mono fun _ hp => chord_partial_limit hp _ _
    exact fun n => (integrable_finsetSum _ (fun i _ => hv i)).aestronglyMeasurable
  simp_rw [integral_finsetSum _ (fun i _ => hv i),t,integral_div] at hl
  exact hl

end Directions.Mantle
