/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Transverse.CGSharpDLattice

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.SharpD

/-! Backward paths in the lattice of an independent simplex. -/

open IntermediateField LocalSize Fibres Tail

variable {d N i : ℕ} {v : Fin d → ℂ} {q x y z : ℂ} {B X : Finset ℂ}
  {C : Coordinates q v}

def starts (C : Coordinates q v) (X : Finset ℂ) : ℕ → ℂ → Finset ℂ
  | 0, y => {y}
  | i+1, y => (pred C X y).biUnion (starts C X i)

theorem offset (hz : z∈starts C X i y) (j : Fin d) :
    q^i*C.get j z-C.get j y∈flag q i := by
  induction i generalizing y with
  | zero =>
    rw [starts,mem_singleton] at hz
    simp [hz]
  | succ i ih =>
    obtain ⟨x,hx,h⟩ := mem_biUnion.mp hz
    have h₁ := flag_shift (ih h)
    have h₂ := horizontal_flag q i ((mem_lattice.mp (mem_pred.mp hx).2).1 j)
    rw [map_sub,C.scalar j (mem_adjoin_simple_self _ _)] at h₂
    rw [mul_sub,←mul_assoc,←pow_succ'] at h₁
    simpa using (flag q (i+1)).add_mem h₁ h₂

theorem separated (hq : q≠0) (hf : FreeTo q N) (hi : i<N) (C : Coordinates q v)
    (X : Finset ℂ) (y : ℂ) :
    (pred C X y : Set ℂ).PairwiseDisjoint (starts C X i) := by
  intro a ha b hb hn
  apply disjoint_left.mpr
  intro z h₁ h₂
  have hu : q*(a-b)∈lattice C := by
    rw [mul_sub]
    simpa using (lattice C).sub_mem (mem_pred.mp ha).2 (mem_pred.mp hb).2
  obtain ⟨hmem,hsum⟩ := mem_lattice.mp hu
  have hz : q*(a-b)=0 := by
    rw [←hsum]
    apply sum_eq_zero
    intro j _
    have hv : C.get j (a-b)∈flag q i := by
      simpa using (flag q i).sub_mem (offset h₂ j) (offset h₁ j)
    have ht := hmem j
    rw [C.scalar j (mem_adjoin_simple_self _ _)] at ht ⊢
    rw [Sharp.axis_zero hf hi hv ht,zero_mul]
  exact hn (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hq))

theorem count_step (hq : q≠0) (hf : FreeTo q N) (hi : i<N) (C : Coordinates q v)
    (X : Finset ℂ) (y : ℂ) :
    (starts C X (i+1) y).card = ∑ x∈pred C X y, (starts C X i x).card :=
  card_biUnion (separated hq hf hi C X y)

theorem starts_subset (hX : X⊆B) (hy : y∈B) (C : Coordinates q v) (i : ℕ) :
    starts C X i y ⊆ B := by
  induction i generalizing y with
  | zero => exact singleton_subset_iff.mpr hy
  | succ i ih => exact biUnion_subset.mpr fun _ hx => ih (hX (mem_pred.mp hx).1)

end Directions.Critical.ComplexGap.SharpD
