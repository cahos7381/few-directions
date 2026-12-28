module

public import Directions.NearMinimum.SpreadPool

/-!
# Keeping observations with at least one anchor outside an extracted conic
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

def restore (a : Diagram P I) (V U : ℕ → Finset ℂ) (X : Finset ℂ) (z : Coeff) (i : ℕ) :=
  U i ∪ if i ∈ support a (locus P z) then ∅ else V i ∩ locus X z

theorem restore_sub (a : Diagram P I) (z : Coeff)
    (hs : ∀ i ∈ I, U i ⊆ V i ∩ (X \ locus X z)) :
    ∀ i ∈ I, restore a V U X z i ⊆ V i ∩ X := by
  intro i hi
  refine union_subset ((hs i hi).trans (inter_subset_inter (Subset.refl _) sdiff_subset)) ?_
  split_ifs
  · exact empty_subset _
  exact inter_subset_inter (Subset.refl _) (locus_subset ..)

theorem restore_thin (a : Diagram P I) (V : ℕ → Finset ℂ) (z : Coeff)
    (hx : X ⊆ P) (hu : a.Thin U q) : a.Thin (restore a V U X z) (q+4) := by
  intro i hi u hn he
  by_cases h : i ∈ support a (locus P z)
  · rw [restore,ite_eq_left h,union_empty]
    exact (hu i hi u hn he).trans (Nat.le_add_right ..)
  have hbad : ¬∀ p ∈ (a.d i).pts, eval p z = 0 :=
    fun hs => h (mem_filter.mpr ⟨hi,fun p hp =>
      mem_filter.mpr ⟨Tri.mem (a.valid _ hi) hp,hs p hp⟩⟩)
  push Not at hbad
  obtain ⟨p,hp,hz⟩ := hbad
  rw [restore,ite_eq_right h,locus,filter_union]
  apply le_trans (card_union_le ..)
  refine Nat.add_le_add (hu i hi u hn he) ?_
  let Y := (V i ∩ locus X z).filter fun x => eval x u = 0
  exact limit (a.g.mono ((locus_subset X z).trans hx)) (fun _ hx => (mem_filter.mp hx).2)
    (show Y ⊆ locus X z from (filter_subset ..).trans inter_subset_right)
    (on_conic.mpr ⟨u,hn,fun x hh =>
      (mem_insert.mp hh).elim (fun e => e ▸ he p hp) (fun h => (mem_filter.mp h).2)⟩) hz

theorem restore_mass (a : Diagram P I) (z : Coeff)
    (hs : ∀ i ∈ I, U i ⊆ V i ∩ (X \ locus X z)) :
    mass I (restore a V U X z) + loss a V X z + mass I (restrictTo V (X \ locus X z)) =
    mass I U + mass I (restrictTo V X) := by
  unfold loss mass support
  rw [sum_filter,←sum_add_distrib,←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have hd : Disjoint (U i) (V i ∩ locus X z) := by
    exact disjoint_left.mpr (fun p hp h =>
      (mem_sdiff.mp (mem_inter.mp (hs i hi hp)).2).2 (mem_inter.mp h).2)
  have hx : (V i ∩ locus X z).card + (V i ∩ (X \ locus X z)).card = (V i ∩ X).card := by
    rw [←card_union_of_disjoint (by
      exact disjoint_left.mpr (fun p hp h =>
        (mem_sdiff.mp (mem_inter.mp h).2).2 (mem_inter.mp hp).2)),←inter_union_distrib_left,
      union_sdiff_of_subset (locus_subset ..)]
  simp only [restrictTo]
  by_cases h : (a.d i).pts ⊆ locus P z
  · have hh : i ∈ support a (locus P z) := mem_filter.mpr ⟨hi,h⟩
    rw [restore,ite_eq_left hh,ite_eq_left h,union_empty];omega
  have hh : i ∉ support a (locus P z) := fun hm => h (mem_filter.mp hm).2
  rw [restore,ite_eq_right hh,ite_eq_right h,card_union_of_disjoint hd];omega

end Spread

end Views

end Directions
