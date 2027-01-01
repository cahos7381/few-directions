/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Local.LCProject
public import Profile31.SecondLower.CGSharpScale

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.SharpD

/-! Coordinates for the integral lattice spanned by the simplex
increments, and predecessor classes for a common multiplier. -/

open IntermediateField LocalSize Tail Fibres

variable {d : ℕ} {v : Fin d → ℂ} {q x y z : ℂ} {B X : Finset ℂ}

def lattice (C : Coordinates q v) : AddSubgroup ℂ where
  carrier := {z | (∀ i, C.get i z∈horizontal) ∧ ∑ i, C.get i z * v i = z}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩
    refine ⟨fun i => by rw [map_add];exact horizontal.add_mem (hx i) (hy i),?_⟩
    simp only [map_add,add_mul,sum_add_distrib,hx',hy']
  neg_mem' := by
    rintro x ⟨hx,hx'⟩
    refine ⟨fun i => by rw [map_neg];exact horizontal.neg_mem (hx i),?_⟩
    simp only [map_neg,neg_mul,sum_neg_distrib,hx']

theorem mem_lattice {C : Coordinates q v} :
    z∈lattice C ↔ (∀ i, C.get i z∈horizontal) ∧ ∑ i, C.get i z * v i = z := Iff.rfl

theorem basis_mem (C : Coordinates q v) (j : Fin d) : v j ∈ lattice C := by
  refine mem_lattice.mpr ⟨fun i => ?_,?_⟩
  · rw [C.basis]
    split
    · exact AddSubgroup.mem_zmultiples _
    exact zero_mem _
  simp [C.basis,ite_mul]

def steps (v : Fin d → ℂ) : Finset ℂ := insert 0 (univ.image v)

def good (B : Finset ℂ) (q : ℂ) (v : Fin d → ℂ) :=
  B.filter fun x => ∀ b∈steps v, q*x+b∈B

def missed (B : Finset ℂ) (q : ℂ) (v : Fin d → ℂ) :=
  B.filter fun x => ∃ b∈steps v, q*x+b∉B

theorem good_subset (B : Finset ℂ) (q : ℂ) (v : Fin d → ℂ) : good B q v⊆B :=
  filter_subset ..

theorem complement (B : Finset ℂ) (q : ℂ) (v : Fin d → ℂ) :
    B \ good B q v = missed B q v := by
  ext x
  simp only [Finset.mem_sdiff,good,missed,mem_filter]
  by_cases hx : x ∈ B <;> simp [hx]

theorem total (B : Finset ℂ) (q : ℂ) (v : Fin d → ℂ) :
    (missed B q v).card+(good B q v).card=B.card := by
  rw [←complement]
  exact card_sdiff_add_card_eq_card (good_subset ..)

theorem image_mem (hx : x∈good B q v) : q*x∈B := by
  simpa using (mem_filter.mp hx).2 0 (mem_insert_self _ _)

theorem successor_mem (hx : x∈good B q v) (i : Fin d) : q*x+v i∈B :=
  (mem_filter.mp hx).2 _ (mem_insert_of_mem (mem_image_of_mem _ (mem_univ _)))

def pred (C : Coordinates q v) (X : Finset ℂ) (y : ℂ) :=
  X.filter fun x => q*x-y∈lattice C

theorem mem_pred {C : Coordinates q v} :
    x∈pred C X y ↔ x∈X ∧ q*x-y∈lattice C := mem_filter

theorem rational_independent (hv : LinearIndependent ℚ⟮q⟯ v) :
    LinearIndependent ℚ v := by
  apply hv.restrict_scalars
  intro a b hab
  simpa [Rat.smul_def] using hab

end Directions.Critical.ComplexGap.SharpD
