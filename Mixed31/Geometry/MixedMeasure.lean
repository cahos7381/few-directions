/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.MixedProfile
public import Lehmer31.Complex.CGForward

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Mixed

open Real Label
open scoped Pointwise Topology
variable {d r b k e C L : ℕ} {q : Fin d → ℂ} {v : Fin r → ℂ}
  {B : Finset (Grid (d+1))} {A : Finset ℂ} {a κ ρ : ℝ}

open Two
variable {u x : ℂ} {S : Finset Chart} {W : Finset ℂ} {w : ℕ}

open Fibres Levels IntermediateField
variable {T : Finset Point} {p z : Point}

variable {K : IntermediateField ℚ ℂ}

variable {f s : ℕ} {τ ζ : ℂ} {X : Finset ℂ}


open Toric (ratios rank generated_height)

theorem denom_integral (hi : IsAlgebraic ℚ u) (hd : denom u=1) : IsIntegral ℤ u := by
  unfold denom at hd
  have h : (primitivePoly u).leadingCoeff=1 ∨ (primitivePoly u).leadingCoeff= -1 := by omega
  rcases h with h|h
  · exact ⟨_,h,Height.primitive_root hi⟩
  exact ⟨-primitivePoly u,by rw [Polynomial.Monic,Polynomial.leadingCoeff_neg,h,neg_neg],
    by change Polynomial.aeval u (-primitivePoly u) = 0; rw [map_neg,Height.primitive_root hi,neg_zero]⟩

theorem log_pos (hu : u≠0) (hi : IsAlgebraic ℚ u) (hn : Infinite u) :
    0<log (weightedMass u) := by
  apply Real.log_pos
  by_cases hd : denom u=1
  · have hx := denom_integral hi hd
    rw [Height.integral_mass hx]
    exact nontorsion_mass hu hn hx
  have := adjoin.finiteDimensional hi.isIntegral
  rw [Height.mass_formula hi]
  have ht := Height.denom_pos u
  apply lt_of_lt_of_le (b:=(denom u:ℝ)) (by exact_mod_cast (show 1<denom u by omega))
  exact le_mul_of_one_le_right (by positivity) (one_le_prod₀ fun _ _ => le_max_left ..)


end Mixed

end ComplexGap

end Directions.Critical
