/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Volume.TVAlong

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Toric.Volume

open Label Module
open scoped Pointwise Topology

open Spike
variable {d n m N : ℕ} {B : Finset (Grid d)} {i : Fin d} {x y : Grid d}

theorem core_in (i : Fin d) (N n : ℕ) : core i N n ⊆ n • along i N := by
  rw [core,image_nsmul]
  apply nsmul_subset_nsmul_left
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  apply spike_sub
  rcases mem_insert.mp hy with rfl|hy
  · rw [map_zero];exact mem_insert_of_mem zero
  obtain ⟨j,_,rfl⟩ := mem_image.mp hy
  by_cases he : j=i
  · subst j
    rw [same]
    exact mem_insert_self ..
  rw [other he]
  exact mem_insert_of_mem (step _)

theorem partition (i : Fin d) (hN : 0<N) (n : ℕ) :
    (n+1) • along i N = core i N (n+1) ∪ pieces i N n := by
  apply Subset.antisymm
  · induction n with
    | zero =>
      intro z hz
      rw [succ_nsmul] at hz
      obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hz
      exact core_step hN (by simpa [core] using hx) hy
    | succ n ih =>
      intro z hz
      rw [succ_nsmul] at hz
      obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hz
      rcases mem_union.mp (ih hx) with hc|hp
      · exact core_step hN hc hy
      exact mem_union_right _ (piece_step hN hp hy)
  apply union_subset (core_in ..)
  intro z hz
  obtain ⟨r,hr,w,hw,rfl⟩ := pieces_mem.mp hz
  rw [succ_nsmul,add_comm]
  apply Finset.add_mem_add
  · exact mem_union_right _ (mem_image_of_mem _ (mem_range.mpr (Nat.lt_succ_of_le hr.le)))
  exact core_in i N n (mem_image_of_mem _ hw)

theorem overlap (i : Fin d) (hN : 0<N) (n : ℕ) :
    core i N (n+1) ∩ pieces i N n = core i N n := by
  ext x
  constructor
  · intro hx
    obtain ⟨hc,hp⟩ := mem_inter.mp hx
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hc
    obtain ⟨r,hr,y,hy,he⟩ := pieces_mem.mp hp
    have h0 : (r:ℤ)=0 := by
      have h := remainder i hr y
      rw [he] at h
      have h' := remainder i hN w
      rw [zero_smul,zero_add,Nat.cast_zero] at h'
      exact h.symm.trans h'
    have he' : r=0 := by exact_mod_cast h0
    rw [he',zero_smul,zero_add] at he
    exact mem_image.mpr ⟨y,hy,he⟩
  intro hx
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hx
  exact mem_inter.mpr ⟨mem_image_of_mem _
    (nsmul_subset_nsmul (Subset.refl _) zero (Nat.le_succ n) hw),
    pieces_mem.mpr ⟨0,hN,w,hw,by simp⟩⟩

end Toric.Volume

end ComplexGap


end Directions.Critical
