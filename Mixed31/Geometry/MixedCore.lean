/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.MixedPhaseLower
public import Toric31.ToricUpper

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


abbrev over (u : ℂ) (q : Fin d → ℂ) :=
  restrictScalars ℚ (adjoin ℚ⟮u⟯ (Set.range q))

theorem Coordinates.vertical (hc : Coordinates X u q f B) : u ∈ Shape.generated X := by
  simpa using hc.free 0

theorem Coordinates.field_le (hc : Coordinates X u q f B) :
    over u q ≤ Toric.scalars X := by
  rw [over,adjoin_adjoin_left,←axes_range]
  apply adjoin_le_iff.mpr
  rintro _ ⟨i,rfl⟩
  exact Toric.generated_mem (hc.free i)

theorem Coordinates.linear (hc : Coordinates X u q f B)
    (hi : LinearIndependent (Toric.scalars X) v) (hz : ζ^f=1)
    (hs : LinearIndependent (over u q) (fun i : Fin s => ζ^i.val)) :
    LinearIndependent (over u q) (core v ζ s) := by
  have hζ := Toric.generated_mem (hc.roots ζ hz)
  have hh := Toric.linear_product hc.field_le hi hs (fun _ => pow_mem hζ _)
  exact hh.comp _ finProdFinEquiv.symm.injective

theorem core_span (v : Fin r → ℂ) (i : Fin r)
    (ht : τ ∈ Submodule.span K (Set.range (fun j : Fin s => ζ^j.val))) :
    τ*v i∈Submodule.span K (Set.range (core v ζ s)) := by
  induction ht using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨j,rfl⟩ := hy
    exact Submodule.subset_span ⟨finProdFinEquiv (i,j),by simp [core]⟩
  | zero => rw [zero_mul];exact zero_mem _
  | add x y _ _ hx hy => rw [add_mul];exact add_mem hx hy
  | smul a y _ hy => rw [smul_mul_assoc];exact Submodule.smul_mem _ _ hy


end Mixed

end ComplexGap

end Directions.Critical
