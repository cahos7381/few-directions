/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Fill.CGFillAlgebraic
public import Lehmer31.CGMain

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap

/-! Exact-cardinality upper bounds for affine mismatch and for a fixed
normalized triangle. The threshold in the universal bound is independent
of the complex multiplier. -/

open Real

variable {q : ℂ} {k : ℕ} {ε : ℝ}

private theorem triangle_of_upper {L R : ℝ} (hq : 1<‖q‖) (hL : 0≤L)
    (h : ∃ A : Finset ℂ, 0∈A ∧ 1∈A ∧ A.card=k ∧ (Fill.cost A q:ℝ)*L ≤ R) :
    ∃ A : Finset ℂ, 0∈A ∧ 1∈A ∧ A.card=k ∧ (excess A (triangle q):ℝ)*L ≤ R := by
  obtain ⟨A,h₀,h₁,ha,hc⟩ := h
  have ht : excess A (triangle q) ≤ Fill.cost A q := triangle_price hq h₀
  exact ⟨A,h₀,h₁,ha,(mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht) hL).trans hc⟩

private theorem log_pos_aux (k : ℕ) : 0 ≤ 1+log (1+k:ℝ) :=
  add_nonneg zero_le_one (log_nonneg (le_add_of_nonneg_right (by positivity)))

/-- Uniform second-order estimate, including both defects and one unit. -/
theorem mismatch_upper_sharp (he : 0<ε) :
    ∀ᶠ k : ℕ in atTop, ∀ q : ℂ, 1<‖q‖ →
      ∃ A : Finset ℂ, 0∈A ∧ 1∈A ∧ A.card=k ∧
        ((1+(A.image (·+1) \ A).card+(A.image (q*·) \ A).card:ℕ):ℝ)*log k ≤
          (k:ℝ)*(log (log k)+1+ε) :=
  Fill.universal he

theorem triangle_upper_sharp (he : 0<ε) :
    ∀ᶠ k : ℕ in atTop, ∀ q : ℂ, 1<‖q‖ →
      ∃ A : Finset ℂ, 0∈A ∧ 1∈A ∧ A.card=k ∧
        (excess A (triangle q):ℝ)*log k ≤ (k:ℝ)*(log (log k)+1+ε) := by
  filter_upwards [eventually_ge_atTop 1,Fill.universal he] with k hk h q hq
  exact triangle_of_upper hq (log_nonneg (by exact_mod_cast hk)) (h q hq)

/-- A uniform estimate for every prescribed size at least two. -/
theorem mismatch_upper_universal :
    ∃ C : ℝ, 0<C ∧ ∀ k : ℕ, 2 ≤ k → ∀ q : ℂ, 1<‖q‖ →
      ∃ A : Finset ℂ, 0∈A ∧ 1∈A ∧ A.card=k ∧
        ((1+(A.image (·+1) \ A).card+(A.image (q*·) \ A).card:ℕ):ℝ)*(1+log (1+k:ℝ)) ≤
          C*k*(1+log (1+log (1+k:ℝ))) :=
  Fill.all_universal

theorem triangle_upper_universal :
    ∃ C : ℝ, 0<C ∧ ∀ k : ℕ, 2 ≤ k → ∀ q : ℂ, 1<‖q‖ →
      ∃ A : Finset ℂ, 0∈A ∧ 1∈A ∧ A.card=k ∧
        (excess A (triangle q):ℝ)*(1+log (1+k:ℝ)) ≤ C*k*(1+log (1+log (1+k:ℝ))) := by
  obtain ⟨C,hC,h⟩ := Fill.all_universal
  exact ⟨C,hC,fun k hk q hq => triangle_of_upper hq (log_pos_aux k) (h k hk q hq)⟩

/-- At a fixed algebraic multiplier the factor log log k disappears. -/
theorem mismatch_upper_algebraic (hq : 1<‖q‖) (hi : IsAlgebraic ℚ q) :
    ∃ C : ℝ, 0<C ∧ ∀ k : ℕ, 2 ≤ k →
      ∃ A : Finset ℂ, 0∈A ∧ 1∈A ∧ A.card=k ∧
        ((1+(A.image (·+1) \ A).card+(A.image (q*·) \ A).card:ℕ):ℝ)*(1+log (1+k:ℝ)) ≤
          C*k :=
  Fill.all_algebraic hq hi

theorem triangle_upper_algebraic (hq : 1<‖q‖) (hi : IsAlgebraic ℚ q) :
    ∃ C : ℝ, 0<C ∧ ∀ k : ℕ, 2 ≤ k →
      ∃ A : Finset ℂ, 0∈A ∧ 1∈A ∧ A.card=k ∧
        (excess A (triangle q):ℝ)*(1+log (1+k:ℝ)) ≤ C*k := by
  obtain ⟨C,hC,h⟩ := Fill.all_algebraic hq hi
  exact ⟨C,hC,fun k hk => triangle_of_upper hq (log_pos_aux k) (h k hk)⟩

/-- A Mahler-measure bound at every sufficiently large size. -/
theorem mismatch_upper_integral (hq : 1<‖q‖) (hi : IsIntegral ℤ q) (he : 0<ε) :
    ∀ᶠ k : ℕ in atTop, ∃ A : Finset ℂ, 0∈A ∧ 1∈A ∧ A.card=k ∧
        ((1+(A.image (·+1) \ A).card+(A.image (q*·) \ A).card:ℕ):ℝ)*(1+log (1+k:ℝ)) ≤
          (k:ℝ)*(log (mass q)+ε) :=
  Fill.integral hq hi he

theorem triangle_upper_integral (hq : 1<‖q‖) (hi : IsIntegral ℤ q) (he : 0<ε) :
    ∀ᶠ k : ℕ in atTop, ∃ A : Finset ℂ, 0∈A ∧ 1∈A ∧ A.card=k ∧
        (excess A (triangle q):ℝ)*(1+log (1+k:ℝ)) ≤ (k:ℝ)*(log (mass q)+ε) := by
  filter_upwards [Fill.integral hq hi he] with k h
  exact triangle_of_upper hq (log_pos_aux k) h

end Directions.Critical.ComplexGap
