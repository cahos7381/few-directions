/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.LCUniversal
public import Profile31.CGSharpEnd

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace LocalSize

/-! The stronger additive limits for three of the five costs. -/

open Real Fibres Sharp

theorem minimum_eq (f : Price) (q : ℂ) (k : ℕ) (mark : Bool) :
    Sharp.minimum f q k mark = leastLoss (fun A => f A q) k mark := by
  unfold Sharp.minimum prices leastLoss eligible
  congr 1
  ext
  simp only [Set.mem_ofPred_eq,and_assoc]

theorem triangle_precise (q : ℕ → ℂ) (hq : ∀ k, Transcendental ℚ (q k))
    (mark : ℕ → Bool) :
    Tendsto (fun k : ℕ => (leastExcess (triangle (q k)) k (mark k):ℝ)*log k/k -
      log (log k)) atTop (nhds 0) := by
  have hh := Sharp.triangle_second.limit hq mark
  simp only [minimum_eq] at hh
  exact hh

theorem pair_precise (q : ℕ → ℂ) (hq : ∀ k, Transcendental ℚ (q k))
    (mark : ℕ → Bool) :
    Tendsto (fun k : ℕ => (leastLoss (either (q k)) k (mark k):ℝ)*log k/k -
      log (log k)) atTop (nhds 0) := by
  have hh := Sharp.pair_second.limit hq mark
  simp only [minimum_eq] at hh
  exact hh

theorem outer_precise (q : ℕ → ℂ) (hq : ∀ k, Transcendental ℚ (q k))
    (mark : ℕ → Bool) :
    Tendsto (fun k : ℕ => (leastLoss (outer (q k)) k (mark k):ℝ)*log k/k -
      log (log k)) atTop (nhds 0) := by
  have hh := Sharp.joint_second.limit hq mark
  simp only [minimum_eq] at hh
  have he : ∀ x : ℂ, (fun A => jointPrice A x) = outer x := by
    intro x
    funext A
    rw [outer,union_sdiff_distrib]
    rfl
  simp_rw [he] at hh
  exact hh

end LocalSize

end ComplexGap

end Directions.Critical
