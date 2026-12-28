module

public import Directions.Occupancy.OccupancyFunctional

/-!
# Occupancy in the sharp range
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical
namespace Directions
namespace Occupancy

variable {P V S : Finset ℂ} {a b c x y z u d : ℂ}

theorem sharp (hg : General P) (hs : V ⊆ P) (hn : 3 ≤ V.card)
    (hm : 2*(lines P).card + 3 < 3*P.card) :
    4*(inner P V).card + 2*(marked V).card ≤ (V.card-2)*(P.card-4) := by
  have h := Nat.mul_le_mul_left 2 (bound hg hs hn)
  rw [← mul_assoc,mul_comm 2 (V.card-2),mul_assoc] at h
  have hs' := Nat.mul_le_mul_left (V.card-2)
    (show 2*((lines P).card-P.card) ≤ P.card-4 by omega)
  omega

theorem triangle (hg : General P) (hs : V ⊆ P) (hn : V.card = 3) :
    2*(inner P V).card ≤ (lines P).card-P.card := by
  have h := bound hg hs hn.ge
  rw [hn] at h
  omega

theorem border_inner (hv : V.Nonempty) (hs : V ⊆ P) (ht : P \ innerPoints P ⊆ V) :
    inner P V = P \ V := by
  unfold inner
  refine filter_true_of_mem (fun x hx => ?_)
  rw [← border_hull hv hs ht]
  exact (mem_inner.mp (by_contra fun h => (mem_sdiff.mp hx).2
    (ht (mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,h⟩)) : x ∈ innerPoints P)).2

theorem hull_six (hg : General P) (hn : 9 ≤ P.card)
    (hm : 2*(lines P).card + 3 < 3*P.card) :
    6 ≤ (P \ innerPoints P).card := by
  by_contra! h
  obtain ⟨V,ht,hs,hv⟩ := exists_subsuperset_card_eq (sdiff_subset (s:=P) (t:=innerPoints P))
    (show (P \ innerPoints P).card ≤ 5 by omega) (by omega)
  have hb := sharp hg hs (by omega) hm
  rw [border_inner (card_pos.mp (by omega)) hs ht,card_sdiff_of_subset hs,hv] at hb
  omega

end Occupancy
end Directions
