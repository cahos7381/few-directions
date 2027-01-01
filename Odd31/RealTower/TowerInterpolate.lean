/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.RealTower.TowerShort

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Explicit logarithmic upper bounds for every pair of sizes. -/

namespace Boundary

namespace Tower

namespace Uniform

variable {n r k m : ℕ}

theorem long_cost (hn : 3 ≤ n) (hr : 3 ≤ r)
    (hu : k < threshold (n+1) r) (hm : (m-k-1)*(3*n) ≤ 8*k) :
    (↑(m-k-1) : ℝ) * (1 + Real.log (1+(k:ℝ)/r)) ≤ 8*(k:ℝ) := by
  have h := log_scale hn hr hu
  apply le_trans (mul_le_mul_of_nonneg_left h (by positivity))
  exact_mod_cast hm

theorem choose_base (hk : 2 ≤ k) (hr : 3 ≤ r) :
    ∃ A : Finset ℝ, 0∈A ∧ 1∈A ∧ A.card = k ∧
      ∀ m : ℕ, m ≤ (angles (board A r)).card + 1 →
        (↑(m-k-1) : ℝ) * (1 + Real.log (1+(k:ℝ)/r)) ≤ 8*↑(max k r) := by
  by_cases hh : k < threshold 3 r
  · refine ⟨segment k,segment_mem.mpr ⟨0,by omega,by simp⟩,
      segment_mem.mpr ⟨1,by omega,by simp⟩,segment_card k,?_⟩
    intro m hm
    exact short_cost hr hh (hm.trans (Nat.add_le_add_right (short_card k r) _))
  obtain ⟨n,hn,hl,hu⟩ := choose_height hr (le_of_not_gt hh)
  have hv : r*n^2*2^n ≤ k := by
    have h : n^2 ≤ n^3 := Nat.pow_le_pow_right (by omega) (by decide)
    exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)) hl
  obtain ⟨t,ht,hg,hg'⟩ := bracket (by omega) hv
  obtain ⟨A,h₀,h₁,hA,ha⟩ := trim (by omega : 2 ≤ n) hr ht hk hg
  refine ⟨A,h₀,h₁,hA,?_⟩
  intro m hm
  have hc := charge hn hr hl hg' (hm.trans (Nat.add_le_add_right ha _))
  apply le_trans (long_cost hn hr hu hc)
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast (le_max_left k r)) (by norm_num)

theorem all_sizes (hk : 2 ≤ k) (hr : 3 ≤ r) :
    ∃ P : Finset ℂ, ¬Collinear ℝ (P : Set ℂ) ∧ (0:ℂ)∈P ∧ (1:ℂ)∈P ∧
      ¬Pattern P 0 1 ∧ (sectionLine P 0 1).card = k ∧ P.card = k+r ∧
      (↑((lines P).card-k-1) : ℝ) * (1 + Real.log (1+(k:ℝ)/r)) ≤ 8*↑(max k r) := by
  obtain ⟨A,h₀,h₁,hA,h⟩ := choose_base hk hr
  have hp₀ : (0:ℂ) ∈ board A r := by simpa using plane_subset A hr (horizontal 2 h₀)
  have hp₁ : (1:ℂ) ∈ board A r := by simpa using plane_subset A hr (horizontal 2 h₁)
  refine ⟨board A r,board_noncollinear hr h₀ h₁,hp₀,hp₁,board_not_pattern A hr,
    (board_section A r).trans hA,by rw [board_card A hr,hA],h _ ?_⟩
  have hc : code 1 ∈ codes (board A r) := by simpa using code_sub_mem hp₁ hp₀ one_ne_zero
  exact (angles_exact hc).symm.le

theorem long_sizes (hk : r ≤ k) (hr : 3 ≤ r) :
    ∃ P : Finset ℂ, ¬Collinear ℝ (P : Set ℂ) ∧ (0:ℂ)∈P ∧ (1:ℂ)∈P ∧
      ¬Pattern P 0 1 ∧ (sectionLine P 0 1).card = k ∧ P.card = k+r ∧
      (↑((lines P).card-k-1) : ℝ) * (1 + Real.log (1+(k:ℝ)/r)) ≤ 8*(k:ℝ) := by
  simpa only [max_eq_left hk] using all_sizes (by omega : 2 ≤ k) hr

end Uniform

end Tower

end Boundary

end Directions.Critical
