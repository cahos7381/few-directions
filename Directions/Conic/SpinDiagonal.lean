module

public import Directions.Conic.SpinPenalty

/-!
# Savings when one square already occurs as a chord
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

theorem square_gain (hx : x∈pairsAt A v) (hm : x*x∈restricted A) :
    2*A.card ≤ (pairsAt A v).card+(restricted A).card+1 := by
  obtain ⟨ha,hb⟩ := mem_filter.mp hx
  have h : translate (v*x) A ∪ translate x A ⊆ insert ((v*x)*(v*x)) (restricted A) := by
    apply union_subset
    · intro z hz
      obtain ⟨y, hy, rfl⟩ := mem_translate_iff.mp hz
      by_cases he : v*x=y
      · subst y; exact mem_insert_self ..
      exact mem_insert_of_mem (mul_mem_restricted hb hy he)
    intro z hz
    obtain ⟨y, hy, rfl⟩ := mem_translate_iff.mp hz
    by_cases he : x=y
    · subst y; exact mem_insert_of_mem hm
    exact mem_insert_of_mem (mul_mem_restricted ha hy he)
  have hc := (card_le_card h).trans (card_insert_le _ _)
  have ht := card_inter_add_card_union (translate (v*x) A) (translate x A)
  rw [card_translate,card_translate,Energy.r_inter,mul_div_cancel_right,Energy.r_filter] at ht
  have he : A.filter (fun z => v∈translate z⁻¹ A) = pairsAt A v := by
    ext z
    simp [pairsAt,mem_translate_inv,mul_comm]
  rw [he] at ht
  omega

theorem fixed_pair (hx : x∈pairsAt A v) (hm : s*v∉restricted A) (he : x∉defect A s) :
    x*x=s/v := by
  obtain ⟨ha,hb⟩ := mem_filter.mp hx
  have hs : s/x=v*x := by
    by_contra hn
    exact hm (mem_restricted.mpr ⟨_,outside ha he,_,hb,hn,by
      rw [mul_comm v,←mul_assoc,div_mul_cancel]⟩)
  have hl := congrArg (fun z => z*x) hs
  simp only [div_mul_cancel] at hl
  rw [hl,mul_assoc,mul_comm v,mul_div_cancel_right]

theorem fixed_bound (hm : s*v∉restricted A) (hc : SquareBound G) :
    (pairsAt A v).card ≤ (defect A s).card+2 := by
  have h : (pairsAt A v \ defect A s).card≤2 := by
    apply hc _ (s/v)
    intro x hx
    exact fixed_pair (mem_sdiff.mp hx).1 hm (mem_sdiff.mp hx).2
  have := le_card_sdiff (defect A s) (pairsAt A v)
  omega

end Turn

end Directions
