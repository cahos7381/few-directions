/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.Geometry.MixedTriple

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

open RealModel

theorem triple_lift (v t : ℝ) :
    liftTemplate {(1,1),(0,v⁻¹),(0,t⁻¹)} = triple v t := by
  ext p
  simp [liftTemplate,liftPoint,triple,Examples.template,Examples.foot,Examples.row]
  tauto

theorem real_algebraic {v t : ℝ} (hv : v ≠ 0) (hi : IsAlgebraic ℚ v)
    (ht : Transcendental ℚ t) (mark : ℕ → Bool) :
    Tendsto (fun k : ℕ =>
      ((Cartesian.leastExcess {(1,1),(0,v⁻¹),(0,t⁻¹)} k (mark k):ℝ)/k)^2 * log k)
      atTop (𝓝 (2*log (weightedMass v))) := by
  have hu := Complex.ofReal_ne_zero.mpr hv
  have hj : IsAlgebraic ℚ (v:ℂ) := (hi.isIntegral.map (IsScalarTower.toAlgHom ℚ ℝ ℂ)).isAlgebraic
  have hx := real_transcendental ht
  have he : AlgebraicIndependent ℚ (fun _ : Fin 1 => (t:ℂ)) :=
    algebraicIndependent_unique_type_iff.mpr hx
  have h := (triple_config hu hx).algebraic_limit hj he mark
  rw [triple_rank hu hj hx] at h
  simp_rw [Cartesian.least_eq,triple_lift]
  convert h using 2
  norm_num [Nat.factorial]
  ring


end Mixed

end ComplexGap

end Directions.Critical
