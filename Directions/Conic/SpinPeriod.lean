module

public import Directions.Conic.SpinShift

/-!
# A complete translate of the difference set appears among the chord directions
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

def DensePair (A : Finset G) (s t : G) :=
  (restricted A).card + (defect A s).card + (defect A t).card + 2 < 2*A.card

theorem DensePair.flip (h : DensePair A s t) : DensePair A t s := by
  unfold DensePair at *;omega

theorem DensePair.step (h : DensePair A s t) (hv : v∈A/A) : v/(t/s)∈A/A := by
  have h₀ := pairs_large hv
  have hn : ¬ pairsAt A v ⊆ A.filter (fun x => t/(s/x)∉A) := by
    intro hh
    have := (card_le_card hh).trans (exceptions A s t)
    unfold DensePair at h
    omega
  obtain ⟨x,hx,he⟩ := not_subset.mp hn
  obtain ⟨hx,hy⟩ := mem_filter.mp hx
  have hz : t/(s/x)∈A := by_contra fun ha => he (mem_filter.mpr ⟨hx,ha⟩)
  rw [show v/(t/s)=v*x/(t/(s/x)) by simp [div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]]
  exact div_mem_div hy hz

theorem full (h : (restricted A).card+(defect A s).card+4<2*A.card) (hc : SquareBound G)
    (hv : v∈A/A) : s*v∈restricted A := by
  let B := A.filter fun x => s/x=v*x
  have ht : B.card≤2 := by
    apply hc B (s/v)
    intro x hx
    have he : s/x=v*x := (mem_filter.mp hx).2
    have hl := congrArg (fun z => z*x) he
    simp only [div_mul_cancel] at hl
    rw [hl,mul_assoc,mul_comm v, mul_div_cancel_right]
  have hn : ¬pairsAt A v ⊆ defect A s ∪ B := by
    intro hh
    have he := (card_le_card hh).trans (card_union_le ..)
    have := pairs_large hv
    omega
  obtain ⟨x,hx,he⟩ := not_subset.mp hn
  obtain ⟨hx,hy⟩ := mem_filter.mp hx
  rw [mem_union,not_or] at he
  have h₁ := outside hx he.1
  have h₂ : s/x≠v*x := fun hn => he.2 (mem_filter.mpr ⟨hx,hn⟩)
  exact mem_restricted.mpr ⟨_,h₁,_,hy,h₂,by simp [div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]⟩

end Turn

end Directions
