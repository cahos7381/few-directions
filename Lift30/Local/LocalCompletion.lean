/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.LatticePlace
public import Mathlib.Analysis.Normed.Field.Instances
public import Mathlib.Analysis.Normed.Module.Completion

/-!
# Proper ultrametric completions from finite residue data
-/

@[expose] public section
noncomputable section
open Filter Metric UniformSpace
open scoped Classical

namespace Directions.BandGap.Lift.Adic

theorem bounded_of_codes {K : Type} [MetricSpace K] {s : Set K}
    (h : ∀ ε : ℝ, 0 < ε → ∃ (I : Type) (_ : Finite I) (f : s → I),
      ∀ x y : s, f x = f y → dist x.val y.val < ε) :
    TotallyBounded s := by
  apply Metric.totallyBounded_iff.mpr
  intro ε hε
  obtain ⟨I,hI,f,hf⟩ := h ε hε
  let g : Set.range f → K := fun i => (Set.rangeSplitting f i).val
  refine ⟨Set.range g,Set.finite_range _,?_⟩
  intro x hx
  let i := Set.rangeFactorization f ⟨x,hx⟩
  exact Set.mem_iUnion₂.mpr ⟨_,Set.mem_range_self (f:=g) i,
    hf ⟨x,hx⟩ (Set.rangeSplitting f i) (Set.apply_rangeSplitting f i).symm⟩

variable {K : Type} [NormedField K]

theorem bounded_balls (hb : TotallyBounded {x : K | ‖x‖ ≤ 1})
    {a : K} (ha : a ≠ 0) (hl : ‖a‖ < 1) (R : ℝ) :
    TotallyBounded {x : K | ‖x‖ ≤ R} := by
  obtain ⟨m,hm⟩ := exists_pow_lt_of_lt_one (show 0 < (|R|+1)⁻¹ by positivity) hl
  let d := a^m
  have hd : d ≠ 0 := pow_ne_zero _ ha
  have he : ‖d‖ * (|R|+1) < 1 := by
    rw [show ‖d‖ = ‖a‖^m from norm_pow _ _]
    exact (lt_div_iff₀ (by positivity : 0 < |R|+1)).mp (by rw [one_div];exact hm)
  apply (hb.image (uniformContinuous_const_smul d⁻¹)).subset
  intro x hx
  refine ⟨d*x,?_,inv_mul_cancel_left₀ hd x⟩
  change ‖d*x‖ ≤ 1
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_left ((show ‖x‖ ≤ R from hx).trans
    ((le_abs_self R).trans (by linarith : |R| ≤ |R|+1))) (norm_nonneg d)).trans he.le

theorem proper_completion (hb : TotallyBounded {x : K | ‖x‖ ≤ 1})
    {a : K} (ha : a ≠ 0) (hl : ‖a‖ < 1) :
    ProperSpace (Completion K) := by
  constructor
  intro x r
  let R := r + ‖x‖ + 1
  have ht := (bounded_balls hb ha hl R).image (Completion.uniformContinuous_coe K)
  apply (ht.closure.isCompact_of_isClosed isClosed_closure).of_isClosed_subset isClosed_closedBall
  intro y hy
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨z,hz⟩ := Completion.denseRange_coe.exists_dist_lt y (lt_min hε zero_lt_one)
  refine ⟨_,⟨z,?_,rfl⟩,(lt_min_iff.mp hz).1⟩
  change ‖z‖ ≤ R
  rw [← Completion.norm_coe,← dist_zero_right]
  have h₁ := dist_triangle (z : Completion K) y 0
  have h₂ := dist_triangle y x 0
  rw [dist_comm _ y] at h₁
  rw [dist_zero_right x] at h₂
  have h₃ := (lt_min_iff.mp hz).2
  change dist y (z : Completion K) < 1 at h₃
  unfold R
  linarith [mem_closedBall.mp hy]

theorem ultra_completion (h : ∀ x y : K, ‖x+y‖ ≤ max ‖x‖ ‖y‖) :
    ∀ x y z : Completion K, dist x z ≤ max (dist x y) (dist y z) := by
  intro x y z
  induction x,y,z using Completion.induction_on₃ with
  | hp => exact isClosed_le (by fun_prop) (by fun_prop)
  | ih x y z =>
    rw [Completion.dist_eq,Completion.dist_eq,Completion.dist_eq]
    simp only [dist_eq_norm]
    simpa only [sub_add_sub_cancel] using h (x-y) (y-z)

end Directions.BandGap.Lift.Adic
