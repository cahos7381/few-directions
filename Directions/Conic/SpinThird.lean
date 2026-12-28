module

public import Directions.Conic.SpinDiagonal

/-!
# The three representations case with one exception
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn

open scoped Classical Pointwise
open Wiring
variable {G : Type*} [CommGroup G] [DecidableEq G] {A E : Finset G} {s t v x y : G}

theorem third (hc : SquareBound G) (hs : (defect A s).card≤1)
    (hk : (restricted A).card+5≤2*A.card) (hn : 4≤A.card)
    (hv : v∈A/A) : s*v∈restricted A := by
  by_contra hm
  have hp := pairs_large hv
  have hb := fixed_bound hm hc
  have hne : v≠1 := by
    intro he
    rw [he,show pairsAt A 1=A by simp [pairsAt]] at hb
    omega
  obtain ⟨x,hx,he⟩ := not_subset.mp (show ¬ pairsAt A v ⊆ defect A s from by
    intro hh;have := card_le_card hh;omega)
  have hm' : s/v∉restricted A := by
    rw [←fixed_pair hx hm he]
    intro hj
    have := square_gain hx hj
    omega
  suffices (pairsAt A v).card≤2 by omega
  apply hc _ (s/v)
  intro y hy
  by_cases hh : y∈defect A s
  · obtain ⟨ha,hb'⟩ := mem_filter.mp hy
    have hd : v*y∉defect A s := by
      intro hd
      have hl := card_le_one.mp hs _ hd _ hh
      exact hne (mul_right_cancel (hl.trans (one_mul _).symm))
    have hi : s/(v*y)=y := by
      by_contra hi
      exact hm' (mem_restricted.mpr ⟨_,outside hb' hd,_,ha,hi,by
        rw [div_mul_eq_div_div,div_mul_cancel]⟩)
    have hl := congrArg (fun z => z*(v*y)) hi
    simp only [div_mul_cancel] at hl
    rw [hl,mul_comm v,←mul_assoc,mul_div_cancel_right]
  exact fixed_pair hy hm hh

end Turn

end Directions
