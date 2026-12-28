module

public import Directions.NearMinimum.SpreadCopies

/-!
# Budgeting the pairs of triangles spent by each extracted conic
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Views

open Corners Grid
open scoped Classical

namespace Spread

variable {I : Finset ℕ} {R : ℕ → Finset Key} {P S O X Y : Finset ℂ}
    {D : Finset ℝ} {i j n r k b q c m N H J K L T W s α β : ℕ}
    {A B : Shape} {z u : Coeff} {p l x y : ℂ} {w μ t : ℝ}
    {E F : Finset (ℕ × ℂ)} {e f : ℕ × ℂ} {Q : ℕ × ℂ → Coeff}

    {U V : ℕ → Finset ℂ} {d : Tri} {G : ℕ × ℂ → Finset ℂ}

theorem Diagram.trace (a : Diagram P I) (hz : z ≠ 0) : Rich.trace P (locus P z) :=
  Or.inl ⟨a.g.mono (locus_subset ..),z,hz,rfl⟩

/-- Pairs that can still contribute on the remaining observer set. -/
def pool (a : Diagram P I) (X : Finset ℂ) := I.offDiag.filter fun t =>
  ∃ z : Coeff, z ≠ 0 ∧ t ∈ (support a (locus P z)).offDiag ∧ (locus X z).Nonempty

theorem use_pair (a : Diagram P I) (hx : X ⊆ P)
    (hz : z ≠ 0) (hh : (locus X z).Nonempty) :
    (pool a (X \ locus X z)).card + (support a (locus P z)).offDiag.card ≤ (pool a X).card := by
  have hi : Disjoint (pool a (X \ locus X z)) (support a (locus P z)).offDiag := by
    apply disjoint_left.mpr
    intro t ht hm
    obtain ⟨_,u,hu,hs,p,hp⟩ := mem_filter.mp ht
    obtain ⟨hi,hj,hd⟩ := mem_offDiag.mp hs
    obtain ⟨hi',hj',_⟩ := mem_offDiag.mp hm
    have he := shared a (a.trace hu) (a.trace hz) hi hj hi' hj' hd
    obtain ⟨hp,h₁⟩ := mem_filter.mp hp
    obtain ⟨hp,h₂⟩ := mem_sdiff.mp hp
    have h : p ∈ locus P u := mem_filter.mpr ⟨hx hp,h₁⟩
    rw [he] at h
    exact h₂ (mem_filter.mpr ⟨hp,(mem_filter.mp h).2⟩)
  rw [←card_union_of_disjoint hi]
  apply card_le_card
  apply union_subset
  · intro t ht
    obtain ⟨ht,u,hu,hs,p,hp⟩ := mem_filter.mp ht
    obtain ⟨hp,h₁⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨ht,u,hu,hs,p,mem_filter.mpr ⟨(mem_sdiff.mp hp).1,h₁⟩⟩
  intro t ht
  exact mem_filter.mpr ⟨offDiag_mono (show support a (locus P z) ⊆ I from filter_subset ..) ht,
    z,hz,ht,hh⟩

def mass (I : Finset ℕ) (V : ℕ → Finset ℂ) := ∑ i ∈ I, (V i).card

def restrictTo (V : ℕ → Finset ℂ) (X : Finset ℂ) (i : ℕ) := V i ∩ X

/-- Count only pairs actually observed with all four points on the trace. -/
def joint (a : Diagram P I) (V : ℕ → Finset ℂ) (Y : Finset ℂ) :=
  mass (support a Y) (restrictTo V Y)

def loss (a : Diagram P I) (V : ℕ → Finset ℂ) (X : Finset ℂ) (z : Coeff) :=
  mass (support a (locus P z)) (restrictTo V (locus X z))

theorem loss_le (a : Diagram P I) (V : ℕ → Finset ℂ) (hx : X ⊆ P) (z : Coeff) :
    loss a V X z ≤ joint a V (locus P z) := by
  apply sum_le_sum
  intro i _
  exact card_le_card (inter_subset_inter (Subset.refl _) (filter_subset_filter _ hx))

theorem loss_size (a : Diagram P I) (V : ℕ → Finset ℂ) (X : Finset ℂ) (z : Coeff) :
    loss a V X z ≤ (support a (locus P z)).card*(locus X z).card := by
  exact (sum_le_card_nsmul _ _ _ (fun _ _ => card_le_card inter_subset_right)).trans_eq
    (smul_eq_mul ..)

end Spread

end Views

end Directions
