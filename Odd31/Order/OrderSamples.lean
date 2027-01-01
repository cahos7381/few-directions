/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Order.OrderPalette

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace OrderTypes

open Atlas

namespace Palette

def verify (i : ℕ) (J : List (ℕ × ℕ)) (T : List (List ℕ)) (e : ℤ) : Bool :=
  match specs[i]? with
  | none => false
  | some q =>
    let S := sequence q
    S.all V.good && good S (pick S J) && table S (pick S J) (quad q.1) == T &&
      bounded J.length T && mass T == e

theorem verify_sound {i : ℕ} {e : ℤ} (J : List (ℕ × ℕ)) (T : List (List ℕ))
    (hv : verify i J T e = true) : energy (board sporadics i) = e := by
  unfold verify at hv
  split at hv
  · contradiction
  next q hq =>
    have hi : i < catalogue.length := by
      rw [catalogue,List.length_map]
      exact (List.getElem?_eq_some_iff.mp hq).choose
    rw [board,sporadics,List.getElem?_append_left hi,catalogue,List.getElem?_map,hq]
    simp only [Bool.and_eq_true,beq_iff_eq] at hv
    obtain ⟨⟨⟨⟨hg,hw⟩,he⟩,hb⟩,hm⟩ := hv
    exact (quad_eq J (sequence_ok (List.mem_of_getElem? hq)) hg hw he hb).symm.trans hm

end Palette

end OrderTypes

end Directions.Critical
