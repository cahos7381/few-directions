/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Coordinates.ToricVolume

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

def core (i : Fin d) (N n : ℕ) :=
  (n • standard d).image (stretch i N)

theorem piece_step (hN : 0<N) (hx : x∈pieces i N n) (hy : y∈along i N) :
    x+y∈pieces i N (n+1) := by
  obtain ⟨r,hr,w,hw,rfl⟩ := pieces_mem.mp hx
  rcases mem_union.mp hy with h|h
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

theorem core_step (hN : 0<N) (hx : x∈core i N n) (hy : y∈along i N) :
    x+y∈core i N (n+1) ∪ pieces i N n := by
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hx
  have lift (j : Fin d) : stretch i N w + stretch i N (unit j) ∈ core i N (n+1) := by
    rw [←map_add]
    apply mem_image_of_mem
    rw [succ_nsmul]
    exact Finset.add_mem_add hw (step j)
  have long : stretch i N w + N • unit i ∈ core i N (n+1) := by simpa [same] using lift i
  have short (r : ℕ) (hr : r<N) : stretch i N w + r • unit i ∈ pieces i N n :=
    pieces_mem.mpr ⟨r,hr,w,hw,add_comm ..⟩
  rcases mem_union.mp hy with h|h
  · obtain ⟨j,_,rfl⟩ := mem_image.mp h
    by_cases he : j=i
    · subst j
      by_cases hn : 1<N
      · exact mem_union_right _ (by simpa using short 1 hn)
      rw [show N=1 by omega] at long ⊢
      exact mem_union_left _ (by simpa using long)
    exact mem_union_left _ (by simpa [other he] using lift j)
  obtain ⟨r,hr,rfl⟩ := mem_image.mp h
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ (mem_range.mp hr)) with h|h
  · exact mem_union_right _ (short r h)
  subst r; exact mem_union_left _ long

end Toric.Volume

end ComplexGap


end Directions.Critical
