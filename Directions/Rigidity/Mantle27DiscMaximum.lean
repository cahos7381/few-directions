module

public import Directions.Rigidity.Mantle27DiscMean

/-!
# A circle maximum principle using a strictly subharmonic quadratic
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle


namespace Disc

open Real Metric
variable {μ ν ρ : Measure ℂ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ρ]
  {B r t R c C e : ℝ} {z w a : ℂ} {F : ℂ → ℂ} {K D : Set ℂ} {u g : ℂ → ℝ}

open scoped ComplexConjugate

theorem re_mean (hr : 0 < r) (hf : AnalyticOnNhd ℂ F (closedBall z r)) :
    circleAverage (fun w => (F w).re) z r = (F z).re := by
  have hi := (hf.continuousOn.mono sphere_subset_closedBall).circleIntegrable hr.le
  have hh : DiffContOnCl ℂ F (ball z |r|) := by
    rw [abs_of_pos hr]
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball z hr.ne']
    exact hf.differentiableOn
  exact (Complex.reCLM.circleAverage_comp_comm hi).trans (congrArg Complex.reCLM hh.circleAverage)

def bowl (z : ℂ) := ‖z‖ ^ 2

theorem bowl_continuous : Continuous bowl := by unfold bowl; fun_prop

theorem bowl_mean (hr : 0 < r) (z : ℂ) :
    circleAverage bowl z r = bowl z + r^2 := by
  let f := fun w : ℂ => (r:ℂ)^2 - (‖z‖:ℂ)^2 + 2*(w*conj z)
  have he : EqOn bowl (fun w => (f w).re) (sphere z |r|) := by
    intro w hw
    rw [abs_of_pos hr,mem_sphere,dist_eq_norm] at hw
    have hn := Complex.normSq_sub w z
    rw [Complex.normSq_eq_norm_sq,hw,Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq] at hn
    simp only [bowl,f,Complex.add_re,Complex.sub_re,← Complex.ofReal_pow,Complex.ofReal_re,
      two_mul]
    linarith only [hn]
  rw [circleAverage_congr_sphere he,re_mean hr (by unfold f; intro _ _; fun_prop)]
  simp only [f,bowl,Complex.mul_conj,Complex.add_re,Complex.sub_re,← Complex.ofReal_pow,
    Complex.ofReal_re,two_mul,
    Complex.normSq_eq_norm_sq]
  ring

/-- At each positive point a single admissible circle suffices.
The compact set may have arbitrary holes. -/
theorem maximum (hd : IsCompact D) (hc : UpperSemicontinuousOn u D)
    (hs : ∀ z ∈ D, 0 < u z → ∃ r : ℝ, 0 < r ∧ sphere z r ⊆ D ∧
      CircleIntegrable u z r ∧ u z ≤ circleAverage u z r) :
    ∀ x ∈ D, u x ≤ 0 := by
  intro x hx
  by_contra! h
  obtain ⟨M,hM⟩ := hd.exists_bound_of_continuousOn bowl_continuous.continuousOn
  obtain ⟨ε,he,hε⟩ := exists_pos_mul_lt h M
  let v := u + ε • bowl
  have hv : UpperSemicontinuousOn v D :=
    hc.add (continuous_const.mul bowl_continuous).continuousOn.upperSemicontinuousOn
  obtain ⟨z,hz,hm⟩ := hv.exists_isMaxOn ⟨x,hx⟩ hd
  have hp : 0 < u z := by
    have hn := hm hx
    have hu : bowl z ≤ M := (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le (hM z hz))
    change u x + ε*bowl x ≤ u z + ε*bowl z at hn
    linarith only [hε,hn,mul_le_mul_of_nonneg_left hu he.le,mul_nonneg he.le
      (show 0 ≤ bowl x by exact sq_nonneg _)]
  obtain ⟨r,hr,hsub,hi,havg⟩ := hs z hz hp
  have hb : CircleIntegrable bowl z r := bowl_continuous.continuousOn.circleIntegrable hr.le
  have hv' : circleAverage v z r ≤ v z := by
    nth_rw 1 [← circleAverage_const (v z) z r]
    apply circleAverage_mono (hi.add hb.const_smul) (circleIntegrable_const _ _ _)
    rw [abs_of_pos hr]
    exact fun _ hw => hm (hsub hw)
  rw [show v = u + ε • bowl from rfl,circleAverage_add hi hb.const_smul,
    circleAverage_smul,bowl_mean hr,smul_eq_mul] at hv'
  change circleAverage u z r + ε*(bowl z + r^2) ≤ u z + ε*bowl z at hv'
  linarith only [hv',havg,mul_pos he (sq_pos_of_pos hr)]

end Disc

end Directions.Mantle
