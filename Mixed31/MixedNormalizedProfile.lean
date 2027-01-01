/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.Geometry.MixedMeasure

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

def normalized (D k e : ℕ) := (D.factorial:ℝ)/(D:ℝ)^D * score D k e

def Limit (T : Finset Point) (D : ℕ) (a : ℝ) :=
  ∀ mark : ℕ → Bool, Tendsto (fun k => normalized D k (leastExcess T k (mark k)))
    atTop (𝓝 a)

def weightOf (u ζ : ℂ) := (degree u ζ:ℝ)*log (weightedMass u)

theorem Coordinates.weight_pos (hc : Coordinates X u q f B)
    (hz : IsPrimitiveRoot ζ f) : 0 < weightOf u ζ :=
  mul_pos (Nat.cast_pos.mpr (phase_positive _ hc.pos hz))
    (log_pos hc.base_ne hc.algebraic hc.infinite)

theorem calibrated (h : Base T p z) (hc : Coordinates (ratios T p) u q f B)
    (hz : IsPrimitiveRoot ζ f) {N : ℕ}
    (hg : Tendsto (fun n : ℕ => ((n • B).card:ℝ)/(n:ℝ)^(d+1))
      atTop (𝓝 ((N:ℝ)/(d+1).factorial))) :
    Limit T (d+1) ((rank T p z:ℝ)*N*weightOf u ζ) := by
  intro mark
  have ht := (profile h hc hz hg mark).const_mul
    (((d+1).factorial:ℝ)/(↑(d+1:ℕ):ℝ)^(d+1))
  convert ht using 2
  · rfl
  unfold leading weightOf
  rw [Nat.cast_mul]
  field_simp

theorem normalized_profile (h : Base T p z) (hc : Coordinates (ratios T p) u q f B)
    (hz : IsPrimitiveRoot ζ f) :
    ∃ N : ℕ, 0<N ∧ 0<weightOf u ζ ∧
      Tendsto (fun n : ℕ => ((n • B).card:ℝ)/(n:ℝ)^(d+1))
        atTop (𝓝 ((N:ℝ)/(d+1).factorial)) ∧
      Limit T (d+1) ((rank T p z:ℝ)*N*weightOf u ζ) := by
  obtain ⟨N,hN,hg,_⟩ := hc.normalized_growth
  exact ⟨N,hN,hc.weight_pos hz,hg,calibrated h hc hz hg⟩


end Mixed

end ComplexGap

end Directions.Critical
