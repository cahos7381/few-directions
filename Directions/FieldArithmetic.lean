module

public import Directions.Arithmetic.Arithmetic28Critical
public import Directions.Arithmetic.Arithmetic28MertensProduct

/-!
# Unconditional phase transition in the least field degree

All analytic inputs have now been proved. The intermediate theorems
parameterized by a limit constant are retained as independent interfaces.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace Directions
open Arithmetic

local notation "κ" => Real.exp (-Real.eulerMascheroniConstant)

/-- The analytic premise used in the degree estimates holds at exp(−γ). -/
theorem Arithmetic.mertens_input : MertensInput κ := Mertens.factorial_limit

/-- The leading constant drops by a factor of two at the critical budget. -/
theorem jamison_degree_limits_unconditional :
    (∀ α : ℝ, 1 < α → α < 3/2 → Tendsto (scaledDegree α) atTop (𝓝 (κ/2))) ∧
    (∀ α : ℝ, 3/2 < α → α ≤ 751/500 → Tendsto (scaledDegree α) atTop (𝓝 (κ/4))) :=
  jamison_degree_limits mertens_input (Real.exp_pos _)

/-- Exact critical lower and upper limits, including the odd subsequence. -/
theorem jamison_degree_critical_unconditional :
    liminf (scaledDegree (3/2)) atTop = κ/4 ∧
    limsup (scaledDegree (3/2)) atTop = κ/2 ∧
    Tendsto (fun j : ℕ => scaledDegree (3/2) (2*j+1)) atTop (𝓝 (κ/2)) :=
  jamison_degree_critical mertens_input (Real.exp_pos _)

/-- No single leading constant works at the transition itself. -/
theorem jamison_degree_critical_no_limit (a : ℝ) :
    ¬ Tendsto (scaledDegree (3/2)) atTop (𝓝 a) := by
  intro h
  obtain ⟨h₁,h₂,_⟩ := jamison_degree_critical_unconditional
  rw [h.liminf_eq] at h₁
  rw [h.limsup_eq] at h₂
  linarith [Real.exp_pos (-Real.eulerMascheroniConstant)]

/-- Critical extremal limits on every progression n = 2(b+Qj). -/
theorem jamison_degree_residue_unconditional {Q : ℕ} (hQ : 0 < Q) (b : ℕ) :
    liminf (evenDegree Q b) atTop = criticalConstant κ Q b ∧
    limsup (evenDegree Q b) atTop = κ/2 :=
  jamison_degree_residue mertens_input (Real.exp_pos _) hQ b

/-- The explicit residue classes modulo six. -/
theorem jamison_degree_mod_six_unconditional :
    liminf (evenDegree 3 0) atTop = κ/4 ∧
    liminf (evenDegree 3 1) atTop = 3*κ/8 ∧
    liminf (evenDegree 3 2) atTop = 3*κ/8 ∧
    Tendsto (fun j : ℕ => scaledDegree (3/2) (2*j+1)) atTop (𝓝 (κ/2)) :=
  jamison_degree_mod_six mertens_input (Real.exp_pos _)

/-- At budget n the normalized cost has finite lower limit and is unbounded
along prime sizes. -/
theorem jamison_degree_endpoint_unconditional :
    liminf (scaledDegree 1) atTop = κ/2 ∧
    ∀ r : ℝ, ∃ᶠ n : ℕ in atTop, n.Prime ∧ r < scaledDegree 1 n :=
  ⟨jamison_degree_endpoint mertens_input (Real.exp_pos _), jamison_degree_unbounded⟩

end Directions
