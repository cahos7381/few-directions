/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.SimplexEnd
public import Facets31.Labels.LabelLaurent

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Toric

open Label
open scoped Pointwise Topology

variable {d n m N : ℕ} {B : Finset (Grid d)} {i : Fin d}

def spike (i : Fin d) (N : ℕ) : Finset (Grid d) :=
  insert (N • Label.unit i) (insert 0 (univ.image Label.unit))

namespace Spike

def standard (d : ℕ) : Finset (Grid d) := insert 0 (univ.image unit)

theorem zero : (0 : Grid d) ∈ standard d := mem_insert_self _ _

theorem step (i : Fin d) : unit i ∈ standard d :=
  mem_insert_of_mem (mem_image_of_mem _ (mem_univ i))

theorem count (n d : ℕ) : (n • standard d).card = (n+d).choose d := by
  have hu : LinearIndependent ℤ (unit (d:=d)) := by
    have h := (Pi.basisFun ℤ (Fin d)).linearIndependent
    rw [show (Pi.basisFun ℤ (Fin d) : Fin d → Grid d) = unit from
      funext (Pi.basisFun_apply ℤ (Fin d))] at h
    exact h
  exact Simplex.card_solid_int hu n

def stretch (i : Fin d) (N : ℕ) : Grid d →+ Grid d where
  toFun x j := if j=i then (N:ℤ)*x j else x j
  map_zero' := by ext j; simp
  map_add' x y := by ext j; simp [mul_add]; split <;> rfl

theorem stretch_at (x : Grid d) : stretch i N x i = (N:ℤ)*x i := ite_eq_left rfl

theorem stretch_away (x : Grid d) {j : Fin d} (h : j ≠ i) : stretch i N x j = x j :=
  ite_eq_right h

theorem same (i : Fin d) (N : ℕ) : stretch i N (unit i) = N • unit i := by
  funext j
  by_cases h : j=i
  · subst j; simp [stretch_at]
  rw [stretch_away _ h]
  simp [unit,h]

theorem other {j : Fin d} (h : j≠i) (N : ℕ) : stretch i N (unit j) = unit j := by
  funext k
  by_cases he : k=i
  · subst k; simp [stretch_at,unit,Ne.symm h]
  exact stretch_away _ he

theorem stretch_inj (hN : 0<N) : Function.Injective (stretch i N) := by
  intro x y he
  funext j
  have h := congrFun he j
  by_cases hj : j=i
  · subst j
    rw [stretch_at,stretch_at] at h
    exact mul_left_cancel₀ (by positivity : (N:ℤ)≠0) h
  rwa [stretch_away _ hj,stretch_away _ hj] at h

end Spike

end Toric

end ComplexGap


end Directions.Critical
