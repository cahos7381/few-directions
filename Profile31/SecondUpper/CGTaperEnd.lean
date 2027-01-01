/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.SecondUpper.CGTaperPair
public import Profile31.Any.CGAnyPrice

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap

/-! Uniform second-order upper bounds for a fixed normalized triangle,
the combined exterior and the two maps with a common multiplier. -/

open Real

variable {q : ℂ} {A : Finset ℂ} {k : ℕ} {ε : ℝ}

theorem triangle_upper_explicit (hq : q≠0) (hk : 2≤k) (hl : 16≤log (log k)) :
    ∃ A : Finset ℂ, 0 ∈ A ∧ 1 ∈ A ∧ A.card = k ∧
      (excess A (triangle q):ℝ)*log k ≤ (k:ℝ)*(log (log k)+15/log (log k)) := by
  obtain ⟨A,h₀,h₁,ha,he⟩ := Taper.explicit hq hk hl
  have ht : excess A (triangle q) ≤ 1+(Tail.joint A q).card := triangle_joint_price hq h₀
  exact ⟨A,h₀,h₁,ha,(mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht)
    (log_natCast_nonneg _)).trans he⟩

theorem joint_upper_second (he : 0<ε) :
    ∀ᶠ k : ℕ in atTop, ∀ q : ℂ, q≠0 →
      ∃ A : Finset ℂ, 0∈A ∧ 1∈A ∧ A.card=k ∧
        ((1+(Tail.joint A q).card:ℕ):ℝ)*log k ≤ (k:ℝ)*(log (log k)+ε) := by
  filter_upwards [eventually_ge_atTop 2,Taper.large 16,Taper.large (15/ε)]
    with k hk hl hr q hq
  obtain ⟨A,h₀,h₁,ha,hu⟩ := Taper.explicit hq hk hl
  have hc : 15/log (log k)≤ε :=
    (div_le_iff₀ (by linarith)).mpr (by rw [mul_comm];exact (div_le_iff₀ he).mp hr)
  exact ⟨A,h₀,h₁,ha,hu.trans (by gcongr)⟩

theorem triangle_upper_second (he : 0<ε) :
    ∀ᶠ k : ℕ in atTop, ∀ q : ℂ, q≠0 →
      ∃ A : Finset ℂ, 0∈A ∧ 1∈A ∧ A.card=k ∧
        (excess A (triangle q):ℝ)*log k ≤ (k:ℝ)*(log (log k)+ε) := by
  filter_upwards [joint_upper_second he] with k h q hq
  obtain ⟨A,h₀,h₁,ha,hu⟩ := h q hq
  have ht : excess A (triangle q) ≤ 1+(Tail.joint A q).card := triangle_joint_price hq h₀
  exact ⟨A,h₀,h₁,ha,(mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht)
    (log_natCast_nonneg _)).trans hu⟩

theorem pair_upper_second (he : 0<ε) :
    ∀ᶠ k : ℕ in atTop, ∀ q : ℂ, q≠0 →
      ∃ A : Finset ℂ, 0∈A ∧ 1∈A ∧ A.card=k ∧
        ((1+(A.filter (fun x => q*x∉A ∨ q*x+1∉A)).card:ℕ):ℝ)*log k ≤
          (k:ℝ)*(log (log k)+ε) := by
  filter_upwards [eventually_ge_atTop 2,Taper.large 17,Taper.large (16/ε)]
    with k hk hl hr q hq
  obtain ⟨A,h₀,h₁,ha,hu⟩ := Taper.pair hq hk hl
  have hc : 16/log (log k)≤ε :=
    (div_le_iff₀ (by linarith)).mpr (by rw [mul_comm];exact (div_le_iff₀ he).mp hr)
  exact ⟨A,h₀,h₁,ha,hu.trans (by gcongr)⟩

theorem pair_lower_second (ha : 2≤A.card) (hs : Transcendental ℚ q) :
    (A.card:ℝ)*(log (log A.card)-501) ≤
      ((A.filter (fun x => q*x∉A ∨ q*x+1∉A)).card:ℝ)*log A.card :=
  Taper.pull_lower ha hs

end Directions.Critical.ComplexGap
