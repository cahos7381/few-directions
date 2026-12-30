module

public import Lift30.Background.Structure.PolarEnds

/-!
# An old axis restores a valid regular polygon with two poles
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Polar

open Chord Trim Solo

variable {P A : Finset ℂ} {p x y : ℂ} {h : ℕ}

namespace Scene

theorem old_order (a : Scene P A p h) (ha : code p ∈ roots h) : h = P.card := by
  have hi := (needed a.toPair a.even_n a.odd_k a.total).2
  have hle := card_le_card (show shared h p A ⊆ hits h p from
    fun _ h => without_axis a.toPair h)
  rw [hits_card a.external,a.old_side ha,card_empty] at hle
  have ht : (touches h p).card ≤ 2 :=
    tangent_bound a.off (fun _ hx => roots_unit a.pos hx)
  have := a.lower
  omega

theorem cover (a : Scene P A p h) (he : h = P.card) : both A = roots h :=
  eq_of_subset_of_card_le (double a.pos a.even a.poly.sub)
    (by rw [card_roots a.pos,he];exact extra a.toPair a.even_n a.odd_k)

theorem no_diameter (a : Scene P A p h) (he : h = P.card) (hx : x ∈ roots h)
    (hc : Through p x y) : y ≠ -x := by
  have hg : General (Trim.figure A p) := by unfold Trim.figure;rw [←a.eq];exact a.gen
  rintro rfl
  apply axis_out hg (fun _ hx => a.unit hx) a.nz a.off (show x ∈ both A by rwa [a.cover he])
  rw [hc.fan_eq (roots_unit a.pos hx) a.off,code,eq_div_iff (by simpa using a.nz)]
  unfold Through at hc
  linear_combination -hc

theorem old_valid (a : Scene P A p h) (ha : code p ∈ roots h) : Twin.Valid h p := by
  refine ⟨by have := a.large;omega,a.even,a.off,?_,a.old_contacts ha⟩
  apply Twin.general_opposite a.pos a.even a.nz a.off
  intro x hx y hy he
  by_contra hn
  have hc := Twin.secant_of_fan a.off (roots_unit a.pos hx) (roots_unit a.pos hy) hn he
  have hs := mem_side a.external hx hy hc hn (a.no_diameter (a.old_order ha) hx hc)
  rw [a.old_side ha] at hs
  simp at hs

theorem order_le (a : Scene P A p h) : h ≤ P.card+6 := by
  by_cases ha : code p ∈ roots h
  · rw [a.old_order ha];omega
  exact a.new_le ha

end Scene

end Polar

end Directions
