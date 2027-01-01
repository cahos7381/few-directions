/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.MixedAlgGeometry
public import Mixed31.Phases.MPFrames
public import Mixed31.MixedCoordinates
public import Mixed31.Algebraic.MixAlgShape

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

def degree (u ζ : ℂ) := (minpoly ℚ⟮u⟯ ζ).natDegree

def core (v : Fin r → ℂ) (ζ : ℂ) (s : ℕ) (j : Fin (r*s)) : ℂ :=
  let i : Fin r × Fin s := finProdFinEquiv.symm j
  ζ^i.2.val * v i.1

def rotate (v : Fin r → ℂ) (f : ℕ) (i : Shape.phases f) (j : Fin r) := (i.val:ℂ)*v j

theorem phase_ne (ht : τ^f=1) (hf : 0<f) : τ≠0 := by
  rintro rfl
  rw [zero_pow hf.ne'] at ht
  exact zero_ne_one ht

theorem phase_one (hf : 0<f) : Nonempty ↥(Shape.phases f) :=
  ⟨1,(Shape.phase_iff hf).mpr (one_pow _)⟩

theorem rotate_phase (v : Fin r → ℂ) (hf : 0<f) (ht : τ^f=1) :
    Neigh.Phase (rotate v f) τ := by
  have hn := phase_ne ht hf
  let g : ↥(Shape.phases f) → ↥(Shape.phases f) :=
    fun i => ⟨τ*i.val,(Shape.phase_iff hf).mpr
      (by rw [mul_pow,ht,one_mul]; exact (Shape.phase_iff hf).mp i.property)⟩
  have hg : Function.Injective g := fun x y he =>
    Subtype.ext (mul_left_cancel₀ hn (congrArg Subtype.val he))
  exact ⟨hn,Equiv.ofBijective g ⟨hg,Finite.surjective_of_injective hg⟩,
    fun i j => (mul_assoc τ (i.val:ℂ) (v j)).symm⟩

theorem rotate_linear (hf : 0<f) (hv : LinearIndependent K v) (i : Shape.phases f) :
    LinearIndependent K (rotate v f i) := by
  have hn := phase_ne ((Shape.phase_iff hf).mp i.property) hf
  apply Fintype.linearIndependent_iff.mpr
  intro g hg
  apply Fintype.linearIndependent_iff.mp hv
  apply mul_left_cancel₀ hn
  rw [mul_zero,←hg,mul_sum]
  exact sum_congr rfl (fun j _ => mul_smul_comm _ _ _)


end Mixed

end ComplexGap

end Directions.Critical
