/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Torus.ExpandBound
public import Profile31.Torus.ExpandPower

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

variable {T : Finset Point} {p : Point} {S : Finset Chart} {U : Finset ℂ}
variable {d k n m : ℕ} {q : Fin d → ℂ}

variable {u η : ℂ} {a : ℤ} {b : Fin d → ℤ}

theorem heightGroup_zpow (hu : u ∈ heightGroup T) (a : ℤ) : u^a ∈ heightGroup T := by
  cases a with
  | ofNat n =>
    change u^(n:ℤ) ∈ heightGroup T
    rw [zpow_natCast]
    exact (heightGroup T).pow_mem hu n
  | negSucc n =>
    rw [zpow_negSucc]
    exact heightGroup_inv ((heightGroup T).pow_mem hu _)

theorem heightGroup_div {v : ℂ} (hu : u ∈ heightGroup T) (hv : v ∈ heightGroup T) :
    u/v ∈ heightGroup T := by
  rw [div_eq_mul_inv]
  exact (heightGroup T).mul_mem hu (heightGroup_inv hv)

/-- The signed radial branch is a sufficient lower-bound criterion. -/
theorem power_branch_lower (he : ∀ z ∈ T, z.2 ≠ 0)
    (hn : ∃ p ∈ T, ∃ z ∈ T, ∃ w ∈ T, determinant p z w ≠ 0)
    (q : Fin d → ℂ) (hq : ∀ i, q i ∈ heightGroup T) (hu : u ∈ heightGroup T)
    (hb : PowerBranch q u a b η) (ha : a ≠ 0) (hη : ‖η‖ = 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ A : Finset ℂ, 2 ≤ A.card →
      c * (A.card:ℝ)^(d+1) ≤ (excess A T:ℝ)^(d+1)*(1+Real.log (1+A.card:ℝ)) := by
  obtain ⟨N,_,hx⟩ := hb.expand ha hη (MixedRank.nonzero he hu)
    (fun i => MixedRank.nonzero he (hq i))
  exact expansion_lower he hn _
    (fun i => (heightGroup T).pow_mem
      (heightGroup_div (heightGroup_zpow (hq i) a) (heightGroup_zpow hu (b i))) N)
    ((heightGroup T).pow_mem (heightGroup_zpow hu a.sign) N) hx

theorem expansion_on_lower (he : ∀ z ∈ T, z.2 ≠ 0)
    (hn : ∃ p ∈ T, ∃ z ∈ T, ∃ w ∈ T, determinant p z w ≠ 0)
    (q : Fin d → ℂ) (hq : ∀ i, q i ∈ heightGroup T) (hu : u ∈ heightGroup T)
    (hb : ExpansionOn q u) :
    ∃ c : ℝ, 0 < c ∧ ∀ A : Finset ℂ, 2 ≤ A.card →
      c * (A.card:ℝ)^(d+1) ≤ (excess A T:ℝ)^(d+1)*(1+Real.log (1+A.card:ℝ)) :=
  power_branch_lower he hn q hq hu hb.powerBranch one_ne_zero norm_one

end ComplexGap


end Directions.Critical
