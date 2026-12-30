module

public import Lift30.Background.Orders.RayHalf

/-!
# The cost of a subset of a regular polygon in a putative counterexample
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Ray

open scoped Classical
open Wiring Corners Jet
variable {P A B U O : Finset ℂ} {a b c d p q x y : ℂ} {F : PlaneMap}
  {h m n v o r s k j L M W : ℕ}

theorem cost (ho : 0 < o) (hu : r+v ≤ m) (hb : m ≤ 8*o)
    (hc : o*(v-L)^2 ≤ r*(M*o + W*v)) :
    (v-L)^2 + M*v ≤ M*m + 8*W*v := by
  have hl : r*(W*v) ≤ 8*o*(W*v) := Nat.mul_le_mul_right _ (by omega)
  have hh := Nat.mul_le_mul_left (M*o) hu
  apply Nat.le_of_mul_le_mul_left _ ho
  linarith only [hc,hl,hh]

def rim (P : Finset ℂ) := P.filter (fun z => ‖z‖ = 1)

theorem near_rim (P : Finset ℂ) :
    P.card ≤ (rim P).card + (poles P).card + 1 := by
  have ht : P ⊆ insert 0 (rim P ∪ poles P) := by
    intro x hx
    by_cases he : x=0
    · exact mem_insert.mpr (Or.inl he)
    rw [mem_insert,mem_union,rim,poles,mem_filter,mem_filter]
    tauto
  have hc := (card_le_card ht).trans (card_insert_le ..)
  exact hc.trans (Nat.add_le_add_right (card_union_le ..) 1)

theorem many (hg : General P) (hn : 2000 ≤ P.card)
    (hm : 2*(lines P).card + 3 < 3*P.card) (hf : ¬fits P) :
    (lines P).card ≤ 8*(poles P).card := by
  by_contra! hc
  have hv := near_rim P
  have hb : P.card ≤ 8*(2*(rim P).card-(lines P).card) := by omega
  apply hf
  refine Wiring.polygon_of_ellipse hg (Corners.conic_rigid hg
    (show rim P ⊆ P from filter_subset ..) (by omega) ?_ (by omega) ?_) hn hm
  · exact OnEllipse.onConic ⟨AffineEquiv.refl ℝ ℂ,fun z hz => (mem_filter.mp hz).2⟩
  have h₁ := Nat.pow_le_pow_left hb 2
  have h₂ := Nat.mul_le_mul_right P.card hn
  nlinarith only [h₁,h₂,hm,hn]

theorem inputs (hg : General P) (hn : 2000 ≤ P.card)
    (hm : 2*(lines P).card + 3 < 3*P.card) (hf : ¬fits P)
    (hs : A ⊆ P) (hh : 0 < h) (ha : A ⊆ roots h) (hv : 3 ≤ A.card)
    (hc : (poles P).card * (A.card-L)^2 ≤ (free P h).card * (M*(poles P).card + W*A.card)) :
    (A.card-L)^2 + M*A.card ≤ M*(lines P).card + 8*W*A.card := by
  have hb := many hg hn hm hf
  exact cost (by have := Jet.lower hg (by omega); omega)
    (unused hg hs ha hh hv) hb hc

end Ray

end Directions
