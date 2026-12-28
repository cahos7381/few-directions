module

public import Directions.Occupancy.LookBridge

/-!
# The combined threshold for the inverse and spectrum theorems
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

variable {C : ℕ} {V P : Finset ℂ} {p : ℂ}

theorem alternatives (hc : 0 < C) (hn : sevenThreshold C ≤ P.card) (hg : General P)
    (hm : (lines P).card ≤ 2*P.card)
    (hs : V ⊆ P) (hv : ∀ x ∈ V, Vertex V x) (ha : P.card ≤ C * V.card) :
    ∃ F : PlaneMap, Alternatives (P.image F) :=
  Views.improved hc hn hg hm hs hv (by omega)

theorem seven_of_convex (hc : 0 < C) (hn : sevenThreshold C ≤ P.card)
    (hg : General P) (hm : (lines P).card + 7 ≤ 2*P.card)
    (hs : V ⊆ P) (hv : ∀ x ∈ V, Vertex V x) (ha : P.card ≤ C*V.card) :
    EllipseOrCentre P :=
  seven_of_alternatives hg hm (alternatives hc hn hg (by omega) hs hv ha)

theorem seven_of_vertices (hc : 0 < C) (hn : sevenThreshold C ≤ P.card)
    (hg : General P) (hm : (lines P).card + 7 ≤ 2*P.card)
    (hv : ∀ x ∈ V, Vertex P x) (ha : P.card ≤ C*V.card+1) :
    EllipseOrCentre P := by
  have hs : V ⊆ P := fun x hx => (hv x hx).mem
  exact seven_of_alternatives hg hm (Views.improved hc hn hg (by omega) hs
    (fun x hx => (hv x hx).of_subset hs hx) ha)

theorem single_seven (hn : 60000 ≤ P.card) (hg : General P)
    (hi : SingleInterior P p) (hm : (lines P).card + 7 ≤ 2*P.card) :
    CentredEllipse P p :=
  ((seven_of_alternatives hg hm (Corners.single_full hg hi hn (by omega))).nonvertex
    hi.1 hi.not_vertex).1

theorem seven_explicit : sevenThreshold 1 = 60000000000000 := by decide

theorem threshold_power (_hc : 0 < C) : sevenThreshold C ≤ 60000000000000 * C^4 :=
  threshold_fourth _

theorem convex_power {n v : ℕ} (hv : v ≤ n) (hn : 0 < n) (hh : 10^15*n^3 ≤ v^4) :
    ∃ C : ℕ, 0 < C ∧ sevenThreshold C ≤ n ∧ n ≤ C*v := by
  obtain ⟨C,hc,hl,ha⟩ := Views.fourth hv hn hh
  exact ⟨C,hc,(threshold_fourth _).trans hl,ha⟩

end Directions
