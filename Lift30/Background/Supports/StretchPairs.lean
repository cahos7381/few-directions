module

public import Lift30.Background.Results.JamisonIsland

/-!
# Parity of the excess of one direction
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Pressure

open scoped Classical Pointwise
open Energy Incidence
variable {G : Type*} [CommGroup G] [DecidableEq G] {A B : Finset G} {x y z : G}
  {k a b n m N u v w h t : ℕ}
variable {c d p q u' v' : G}
theorem even_edges (A : Finset G) (c : G) : Even (endpoints A c).card := by
  let S := endpoints A c
  let D := fun x : G => WellOrderingRel x (c/x)
  have hi (x) (hx : x∈S) : D (c/x) ↔ ¬D x := by
    unfold D
    rw [div_div_cancel]
    exact ⟨fun h h' => asymm h h',fun hn => by
      by_contra hm
      exact nonfixed hx (Std.Trichotomous.trichotomous _ _ hn hm)⟩
  have h : (S.filter D).card=(S.filter fun x => ¬D x).card := by
    refine card_bij' (fun x _ => c/x) (fun y _ => c/y) ?_ ?_
      (fun x _ => div_div_cancel ..) (fun y _ => div_div_cancel ..)
    · intro x hx
      obtain ⟨ha,hb⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨reflect_mem ha,fun h => (hi x ha).mp h hb⟩
    intro x hx
    obtain ⟨ha,hb⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨reflect_mem ha,(hi x ha).mpr hb⟩
  refine ⟨(S.filter D).card,?_⟩
  exact ((congrArg ((S.filter D).card+·) h).trans (S.card_filter_add_card_filter_not D)).symm

theorem even_excess (A : Finset G) (z : G) : Even (excess A z) := by
  obtain ⟨v,hv⟩ := even_edges A z
  rw [excess,hv]
  exact ⟨v-1,by omega⟩

end Pressure

end Directions
