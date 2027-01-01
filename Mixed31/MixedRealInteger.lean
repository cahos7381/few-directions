/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.MixedReal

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

open RealModel Examples

theorem triple_active (hu : u ≠ 0) (hi : IsAlgebraic ℚ u) (ht : Transcendental ℚ x) :
    ¬Flat (triple u x) := by
  have h := triple_config hu ht
  intro hf
  have he := hf _ h.first _ h.second _ (mem_foot (mem_insert_self u {x}) 1)
  simp only [Examples.row,foot,determinant,Nat.cast_zero] at he
  have hh : u⁻¹ = x⁻¹ := by linear_combination -he
  exact ht ((inv_inj.mp hh) ▸ hi)

theorem real_integer {t : ℝ} (hb : 2≤b) (ht : Transcendental ℚ t) (mark : ℕ → Bool) :
    Tendsto (fun k : ℕ =>
      ((Cartesian.leastExcess {(1,1),(0,(b:ℝ)⁻¹),(0,t⁻¹)} k (mark k):ℝ)/k)^2 * log k)
      atTop (𝓝 (2*log b)) := by
  have hu : (b:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hi : IsAlgebraic ℚ (b:ℂ) := (isIntegral_natCast (R:=ℚ) b).isAlgebraic
  have hx := real_transcendental ht
  have he : AlgebraicIndependent ℚ (fun _ : Fin 1 => (t:ℂ)) :=
    algebraicIndependent_unique_type_iff.mpr hx
  have h := (triple_config hu hx).limit (triple_active hu hi hx) he hb mark
  rw [triple_rank hu hi hx] at h
  simp_rw [Cartesian.least_eq,triple_lift,Complex.ofReal_natCast]
  convert h using 2
  norm_num [Nat.factorial]
  ring


end Mixed

end ComplexGap

end Directions.Critical
