/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.Simplex.MixedSharpLower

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

/-- The directed vertex boundary for a finite system of affine maps.
Duplicate outputs are counted only once. -/
def star (u : ℂ) (q : Fin d → ℂ) (v : Fin r → ℂ) : Finset Chart :=
  (univ.image fun i => ((1:ℂ),v i)) ∪
    insert (u,0) (univ.image fun j => (q j,(0:ℂ)))

theorem star_card (u : ℂ) (q : Fin d → ℂ) (v : Fin r → ℂ) :
    (star u q v).card ≤ r + (d+1) := by
  apply (card_union_le _ _).trans
  exact Nat.add_le_add (card_image_le.trans (by simp))
    ((card_insert_le _ _).trans (Nat.add_le_add_right (card_image_le.trans (by simp)) _))

theorem star_step (u : ℂ) (q : Fin d → ℂ) (v : Fin r → ℂ) (A : Finset ℂ) (i : Fin r) :
    Step A (joint (star u q v) A).card (v i) := by
  refine ⟨add_left_injective _, card_le_card ?_⟩
  intro z hz
  obtain ⟨h,hz'⟩ := mem_sdiff.mp hz
  refine mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨(1,v i),
    mem_union_left _ (mem_image_of_mem _ (mem_univ i)),?_⟩,hz'⟩
  rwa [show act (1,v i) = (· + v i) by funext t; simp [act]]

theorem target_size (S : Finset Chart) (A : Finset ℂ) :
    (A ∪ outputs S A).card ≤ A.card + (joint S A).card := by
  have h := card_union_le A (outputs S A \ A)
  rwa [union_sdiff_self_eq_union] at h

theorem star_into (u : ℂ) (q : Fin d → ℂ) (v : Fin r → ℂ) (A : Finset ℂ)
    (i : Fin (d+1)) :
    A.image (fun x => (Fin.cons u q : Fin (d+1) → ℂ) i*x+0) ⊆ A ∪ outputs (star u q v) A := by
  have hi : ((Fin.cons u q : Fin (d+1) → ℂ) i,(0:ℂ))∈star u q v := by
    apply mem_union_right
    cases i using Fin.cases with
    | zero => rw [Fin.cons_zero]; exact mem_insert_self _ _
    | succ j =>
      rw [Fin.cons_succ]
      exact mem_insert_of_mem (mem_image_of_mem _ (mem_univ j))
  exact fun _ hx => mem_union_right _ (mem_biUnion.mpr ⟨_,hi,hx⟩)

def starFrame (b : ℕ) (hi : AlgebraicIndependent ℚ q)
    (hv : LinearIndependent (Label.field q) v) (A : Finset ℂ) :
    Frame b q v A 1 (joint (star b q v) A).card where
  independent := hi
  vectors := hv
  step i := by rw [one_mul]; exact star_step b q v A i
  target := A ∪ outputs (star b q v) A
  includeBase := subset_union_left
  bound := target_size _ _
  offset := fun _ => 0
  into := star_into b q v A


end Mixed

end ComplexGap

end Directions.Critical
