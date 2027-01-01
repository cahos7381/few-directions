/-
Few Directions Project. Apache-2.0.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Label
open Real

/-- The finite estimate produced by the fibre label argument. All real
parameters are free subject to the displayed constraints. -/
def Estimate (d r C k e : ℕ) : Prop :=
  ∀ (m M : ℕ), 0 < m → 0 < M → ∀ (α β ρ y c : ℝ),
  0 < α → α < β → β < ρ → 0 < y → 0 ≤ c →
  c^d * (d.factorial:ℝ) ≤ (d:ℝ)^d →
  let u : ℝ := ((m:ℝ)*M)^d
  let w : ℝ := ((m:ℝ)*M+1)^d
  let R : ℝ := u*((d:ℝ)+1)*M^d*e/(β-α)
  let F : ℝ := u*(C*Real.exp ρ + ρ*d*m)*e/(ρ-β)
  c*(((d:ℝ)+1)*(u*k-(R+F)) - (u*k*Real.log k/(r*α))/y^d) ≤
    y*d*(w*((k:ℝ)+e)-u*k+R)

end Label

end ComplexGap


end Directions.Critical
