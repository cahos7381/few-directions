module

public import Directions.Rigidity.Trace27GridZero

/-!
# An injection from edge currents to sublevel vertex and face data
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Wolff.Lattice

open scoped Classical
variable {n i j : ℕ} {t B R h M : ℝ} {u : ℕ → ℕ → ℝ}
variable {X Y : Mesh}


abbrev Values (S : Finset Node) := ↥S → ℝ
abbrev EdgeData (n : ℕ) (u : Mesh) (t : ℝ) :=
  Values (east n u t) × Values (north n u t)

def readAt (S : Finset Node) (p : Node) : Values S →ₗ[ℝ] ℝ :=
  if hp : p ∈ S then LinearMap.proj ⟨p,hp⟩ else 0

def rowL (n : ℕ) (u : Mesh) (t : ℝ) : ℕ → ℕ → (EdgeData n u t →ₗ[ℝ] ℝ)
  | 0, _ => 0
  | i+1, j => (readAt (east n u t) (i,j)).comp (LinearMap.fst ℝ _ _)

def colL (n : ℕ) (u : Mesh) (t : ℝ) : ℕ → ℕ → (EdgeData n u t →ₗ[ℝ] ℝ)
  | _, 0 => 0
  | i, j+1 => (readAt (north n u t) (i,j)).comp (LinearMap.snd ℝ _ _)

def row (x : EdgeData n u t) : Mesh := fun i j => rowL n u t i j x
def col (x : EdgeData n u t) : Mesh := fun i j => colL n u t i j x

theorem extended (x : EdgeData n u t) : Flow n u t (row x) (col x) := by
  refine ⟨fun _ => rfl,fun _ => rfl,?_,?_⟩
  · intro i j he
    simp [row,rowL,readAt,he]
  · intro i j he
    simp [col,colL,readAt,he]

def vertexL (n : ℕ) (u : Mesh) (t : ℝ) : EdgeData n u t →ₗ[ℝ] Values (nodes n u t) :=
  LinearMap.pi fun p =>
    rowL n u t (p.val.1+1) p.val.2 - rowL n u t p.val.1 p.val.2 +
    colL n u t p.val.1 (p.val.2+1) - colL n u t p.val.1 p.val.2

def faceL (n : ℕ) (u : Mesh) (t : ℝ) : EdgeData n u t →ₗ[ℝ] Values (faces n u t) :=
  LinearMap.pi fun p => ∑ k ∈ range (p.val.2+1), rowL n u t (p.val.1+1) k

def tally (n : ℕ) (u : Mesh) (t : ℝ) :
    EdgeData n u t →ₗ[ℝ] Values (nodes n u t) × Values (faces n u t) :=
  (vertexL n u t).prod (faceL n u t)

theorem tally_zero (x : EdgeData n u t) (hx : tally n u t x = 0) :
    Silent n u t (row x) (col x) := by
  refine ⟨extended x,?_,?_⟩
  · intro i j hp
    exact congrFun (congrArg Prod.fst hx) ⟨(i,j),hp⟩
  · intro i j hp
    have hh : faceL n u t x ⟨(i,j),hp⟩ = 0 := congrFun (congrArg Prod.snd hx) ⟨(i,j),hp⟩
    simpa only [faceL,stream,row,LinearMap.pi_apply,LinearMap.sum_apply] using hh

theorem tally_injective (rise : rising n u) (t : ℝ) :
    Function.Injective (tally n u t) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro x hx
  have hz := tally_zero x hx
  apply Prod.ext
  · funext p
    rcases p with ⟨⟨i,j⟩,hp⟩
    simpa [row,rowL,readAt,hp] using hz.horizontal rise hp
  · funext p
    rcases p with ⟨⟨i,j⟩,hp⟩
    simpa [col,colL,readAt,hp] using hz.vertical rise hp

theorem euler (rise : rising n u) (t : ℝ) :
    (east n u t).card + (north n u t).card ≤ (nodes n u t).card + (faces n u t).card := by
  have hh := LinearMap.finrank_le_finrank_of_injective (tally_injective rise t)
  simpa only [EdgeData, Values, Module.finrank_prod, Module.finrank_pi, Fintype.card_coe] using hh

end Wolff.Lattice

end Directions
