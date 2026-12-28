module

public import Directions.Conic.SpinContinue

/-!
# A criterion using the actual difference multiplicities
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

theorem step_of_many (h : (defect A s).card+(defect A t).card<(pairsAt A v).card) : v/(t/s)∈A/A := by
  have hn : ¬ pairsAt A v ⊆ A.filter (fun x => t/(s/x)∉A) := by
    intro hh
    have := (card_le_card hh).trans (exceptions A s t)
    omega
  obtain ⟨x,hx,he⟩ := not_subset.mp hn
  obtain ⟨hx,hy⟩ := mem_filter.mp hx
  have hz : t/(s/x)∈A := by_contra fun ha => he (mem_filter.mpr ⟨hx,ha⟩)
  rw [show v/(t/s)=v*x/(t/(s/x)) by simp [div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]]
  exact div_mem_div hy hz

theorem side_of_many (h : (defect A s).card+(defect A t).card<(pairsAt A v).card) (hst : s≠t) :
    s*v∈restricted A ∨ t/v∈restricted A := by
  let C := (pairsAt A v).filter fun y => v*y∈defect A t
  have hc : C.card≤(defect A t).card :=
    card_le_card_of_injOn (fun y => v*y) (fun _ hy => (mem_filter.mp hy).2)
      (mul_right_injective v).injOn
  have hn : ¬ pairsAt A v ⊆ defect A s ∪ C := by
    intro hi
    have := (card_le_card hi).trans (card_union_le ..)
    omega
  obtain ⟨y,hy,hn⟩ := not_subset.mp hn
  obtain ⟨ha,hb⟩ := mem_filter.mp hy
  rw [mem_union,not_or] at hn
  have hs := outside ha hn.1
  have ht := outside hb (show v*y∉defect A t from fun hh => hn.2 (mem_filter.mpr ⟨hy,hh⟩))
  by_cases he : s/y=v*y
  · right
    have hx : t/(v*y)≠y := by
      intro hu
      apply hst
      have h₁ := congrArg (fun z => z*y) he
      have h₂ := congrArg (fun z => z*(v*y)) hu
      simp only [div_mul_cancel] at h₁ h₂
      exact h₁.trans ((mul_comm _ _).trans h₂.symm)
    exact mem_restricted.mpr ⟨_,ht,_,ha,hx,by rw [div_mul_eq_div_div,div_mul_cancel]⟩
  left
  exact mem_restricted.mpr ⟨_,hs,_,hb,he,by
    rw [mul_comm v,←mul_assoc,div_mul_cancel]⟩

theorem r_eq (A : Finset G) (v : G) : Energy.r A v=(pairsAt A v).card := by
  rw [Energy.r_filter]
  congr 1
  ext x
  simp [pairsAt,mem_translate_inv,mul_comm]

theorem pairs_complete (hv : v∈A/A) :
    2*A.card≤(pairsAt A v).card+(A*A).card := by
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_div.mp hv
  have h := card_le_card (t:=A*A) (union_subset (translate_subset_mul hx) (translate_subset_mul hy))
  have ht := card_inter_add_card_union (translate x A) (translate y A)
  rw [card_translate,card_translate,Energy.r_inter,r_eq] at ht
  omega

end Turn

end Directions
