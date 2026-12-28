module

public import Directions.Conic.JamisonBlocks

/-!
# Large reflection matchings force periods of the difference set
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

def defect (A : Finset G) (s : G) := A.filter fun x => s/x∉A

def pairsAt (A : Finset G) (v : G) := A.filter fun x => v*x∈A

theorem pairs_large (hv : v∈A/A) :
    2*A.card ≤ (pairsAt A v).card+(restricted A).card+2 := by
  have h := Energy.r_lower hv
  rw [Energy.r_filter] at h
  have he : A.filter (fun x => v∈translate x⁻¹ A) = pairsAt A v := by
    ext x
    simp [pairsAt,mem_translate_inv,mul_comm]
  rwa [he] at h

theorem outside (hx : x∈A) (h : x∉defect A s) : s/x∈A :=
  by_contra fun hn => h (mem_filter.mpr ⟨hx,hn⟩)

theorem exceptions (A : Finset G) (s t : G) :
    (A.filter fun x => t/(s/x)∉A).card ≤ (defect A s).card+(defect A t).card := by
  let B := (A.filter fun x => t/(s/x)∉A) \ defect A s
  have hb : B.card ≤ (defect A t).card := by
    apply card_le_card_of_injOn (fun x => s/x)
    · intro x hx
      obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
      obtain ⟨ha,he⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨outside ha hn,he⟩
    intro x _ y _ he
    exact div_right_injective he
  have hu : (A.filter fun x => t/(s/x)∉A) ⊆ defect A s ∪ B := by
    intro x hx
    by_cases h : x∈defect A s
    · exact mem_union_left _ h
    exact mem_union_right _ (mem_sdiff.mpr ⟨hx,h⟩)
  exact (card_le_card hu).trans ((card_union_le ..).trans (Nat.add_le_add_left hb _))

end Turn

end Directions
