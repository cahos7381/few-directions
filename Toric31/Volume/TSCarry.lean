/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Volume.TSPieces

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Toric.Spike

open Label
open scoped Pointwise Topology

variable {d n m N : ℕ} {B : Finset (Grid d)} {i : Fin d}

def along (i : Fin d) (N : ℕ) :=
  (univ.image Label.unit) ∪ ((range (N+1)).image (fun r => r • Label.unit i))

theorem spike_sub (i : Fin d) (N : ℕ) : spike i N ⊆ along i N := by
  have hmem (a : ℕ) (ha : a≤N) : a • unit i ∈ along i N :=
    mem_union_right _ (mem_image_of_mem _ (mem_range.mpr (Nat.lt_succ_of_le ha)))
  intro y hy
  rcases mem_insert.mp hy with rfl|hy
  · exact hmem N le_rfl
  rcases mem_insert.mp hy with rfl|hy
  · simpa using hmem 0 (Nat.zero_le _)
  exact mem_union_left _ hy

theorem carry {y : Grid d} {r a : ℕ} (hr : r<N) (ha : a≤N)
    (hy : y∈n • standard d) :
    r • unit i + stretch i N y + a • unit i ∈ pieces i N (n+1) := by
  rw [add_right_comm,←add_smul]
  apply pieces_mem.mpr
  by_cases h : r+a<N
  · exact ⟨r+a,h,y,nsmul_subset_nsmul (Subset.refl _) zero (Nat.le_succ n) hy,rfl⟩
  refine ⟨r+a-N,by omega,y+unit i,?_,?_⟩
  · rw [succ_nsmul]
    exact Finset.add_mem_add hy (step i)
  rw [map_add,same,←add_assoc,add_right_comm,←add_smul,Nat.sub_add_cancel (by omega)]

theorem sub_pieces (hN : 0<N) (ha : B ⊆ along i N) (n : ℕ) :
    n • B ⊆ pieces i N n := by
  induction n with
  | zero =>
    intro z hz
    rw [zero_smul,Finset.mem_zero] at hz
    exact pieces_mem.mpr ⟨0,hN,0,zero_mem_nsmul zero,by simp [hz]⟩
  | succ n ih =>
    intro z hz
    rw [succ_nsmul] at hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hz
    obtain ⟨r,hr,w,hw,rfl⟩ := pieces_mem.mp (ih hx)
    rcases mem_union.mp (ha hy) with h|h
    · obtain ⟨j,_,rfl⟩ := mem_image.mp h
      by_cases he : j=i
      · subst j
        simpa using carry (i:=i) hr (show 1≤N from hN) hw
      refine pieces_mem.mpr ⟨r,hr,w+unit j,?_,?_⟩
      · rw [succ_nsmul]
        exact Finset.add_mem_add hw (step j)
      rw [map_add,other he,add_assoc]
    obtain ⟨a,hb,rfl⟩ := mem_image.mp h
    exact carry hr (Nat.le_of_lt_succ (mem_range.mp hb)) hw

theorem sandwich (hN : 0<N) (hs : spike i N ⊆ B) (ha : B ⊆ along i N) (n : ℕ) :
    (n • B).card ≤ N * (n+d).choose d ∧ N * (n+d).choose d ≤ ((n+N) • B).card := by
  rw [←pieces_card i hN n]
  exact ⟨card_le_card (sub_pieces hN ha n), card_le_card (pieces_sub hs n)⟩

end Toric.Spike

end ComplexGap


end Directions.Critical
