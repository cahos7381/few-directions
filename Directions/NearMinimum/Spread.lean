module

public import Directions.NearMinimum.SpreadSlope

/-!
# Direction diversity and sharp conic stability via observed triangles
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Views.Spread
variable {P O : Finset ℂ} {I : Finset ℕ} {d : ℕ → Tri} {V : ℕ → Finset ℂ} {D h b m : ℕ}

/-- Quantitative expansion or a conic with many recorded pairs.
The triangles can meet one another in one point. They cannot be related by
a translation followed by scalar multiplication, of either sign. -/
theorem direction_triangle_expansion (hp : General P) (a : Family P I d) (ho : O ⊆ P)
    (hn : 10^10 ≤ O.card) (hr : 16 ≤ I.card) (hs : ∀ i ∈ I, V i ⊆ O)
    (hu : Legal I d V) (hm : I.card*O.card ≤ 2*mass I V)
    (hl : O.card^4 ≤ I.card^7) (ht : I.card^2 ≤ O.card^5) :
    (∃ X ⊆ P, OnConic X ∧ I.card*O.card < 1024*onTrace I d V X) ∨
      O.card^13*I.card^2 ≤ (16*10^12*(observations I d V).card)^9 :=
  (a.dense hp ho hn hr hs hu hm).imp_right (fun t => t.middle hl ht)

/-- Cubic dependence on the average stabbing bound for a linear collection
of triangles. There is no condition that the point set be convex. -/
theorem direction_triangle_stabbing (hp : General P) (a : Family P I d)
    (hc : 2 ≤ D) (hb : 0<b) (hh : 0<h) (hs : Stabbing I d P h)
    (hr : I.card ≤ P.card) (hr' : P.card ≤ b*I.card) (hm : (lines P).card ≤ D*P.card)
    (hn : 10^31*D^7 ≤ P.card) (ht : 10^25*D^5*b^4*h^3 ≤ P.card) :
    ∃ U ⊆ P, OnConic U ∧ P.card ≤ U.card+2*(D-1) ∧
      ∀ B ⊆ P, OnConic B → 2*D+2 < B.card → B ⊆ U :=
  a.sharp hp hc hn hm hr hh hs (cubic hc hb hr' ht)

/-- Without six points on a conic a sharper fourth-power bound holds. -/
theorem direction_triangle_no_six (hp : General P) (a : Family P I d)
    (hn : 6 ≤ P.card) (hr : I.card ≤ P.card) (hb : P.card ≤ b*I.card)
    (hh : 0<h) (hs : Stabbing I d P h)
    (hcap : ∀ X ⊆ P, OnConic X → X.card ≤ 5) :
    P.card^4 ≤ 12288*b^3*(max P.card (lines P).card)^3*h^2 :=
  a.no_six hp hn hr hb (le_max_left ..) (le_max_right ..) hh hs hcap

end Directions
