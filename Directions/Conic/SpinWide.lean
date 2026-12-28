module

public import Directions.Conic.SpinMany

/-!
# Using all products leaves no loss for fixed points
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

def Wide (A : Finset G) (s t : G) :=
  (A*A).card+(defect A s).card+(defect A t).card<2*A.card

theorem Wide.many (h : Wide A s t) (hv : v∈A/A) :
    (defect A s).card+(defect A t).card<(pairsAt A v).card := by
  have := pairs_complete hv
  unfold Wide at h
  omega

theorem Wide.track (h : Wide A s t) : Track A s t :=
  ⟨fun hv => step_of_many (h.many hv),fun he hv => side_of_many (h.many hv) he⟩

theorem Wide.order (h : Wide A s t) : (A/A).card≤(A*A).card := by
  apply card_le_card_of_injOn (fun v => s*v) _ (mul_right_injective s).injOn
  intro v hv
  obtain ⟨y,hy,hn⟩ := not_subset.mp (show ¬pairsAt A v ⊆ defect A s from by
    intro hc
    have := card_le_card hc
    have he := h.many hv
    omega)
  obtain ⟨ha,hb⟩ := mem_filter.mp hy
  have hh := mul_mem_mul (outside ha hn) hb
  rwa [mul_comm v,←mul_assoc,div_mul_cancel] at hh

end Turn

end Directions
