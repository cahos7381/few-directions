module

public import Addenda.Configurations.EraseFilter

/-!
# The change in the three matching counts
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners
open scoped Classical
open Trim LinearBound

namespace Triple
namespace Deletion

variable {h i j k l n m d e f : ℕ} {z x y p u v w a b c t : ℂ}
variable {O A B X Y U : Finset ℂ} {S T : Finset (Finset ℂ)}

def indicator (e : ℕ) := if e = 2 then 0 else 1

variable (g : Grid O (roots h) u h) (hx : t ∈ roots h)
include g hx

theorem diam :
    (diameters ((roots h).erase t)).card + 1 = h/2 := by
  have ht := drop_diam (roots h) t
  have he : t ∈ (diameters (roots h)).biUnion id := by
    rw [diam_decomp]
    exact mem_filter.mpr ⟨hx,Moving.neg_root g.pos g.even hx⟩
  rwa [marked (diam_pair _) t,ite_eq_left he,g.diam_full] at ht

theorem edge_mark :
    (through (edges (roots h) (code u)) t).card = indicator (scale (code u) t) := by
  have hm : mate (code u) t ∈ roots h := inv_root g.pos (Moving.neg_root g.pos g.even g.old) hx
  rw [marked (edges_disjoint g.pair.zero _),edge_union g.pair.zero]
  simp only [mem_filter,hx,hm,true_and,indicator,fixed g hx,ne_eq]
  split_ifs <;> tauto

theorem overlapped :
    (through (overlap (roots h) (code u)) t).card = indicator (scale (code u) t) := by
  rw [←edge_mark g hx,marked g.pair.overlap_disjoint,marked (edges_disjoint g.pair.zero _),
    g.pair.overlap_union,full_core g.pos g.even]

end Deletion
end Triple

end Trace

end Directions
