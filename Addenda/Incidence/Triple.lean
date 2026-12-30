module

public import Addenda.Incidence.TripleLinear

/-!
# Linear coefficients and periodic exact counts for six-point conics
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Trace Trace.Triple Trim Corners
open scoped Classical

variable {P A : Finset ℂ} {h n : ℕ} {u : ℂ}

/-- Exact reduction on an arbitrary punctured polygon to two parameter
counts and at most 840 exceptional vertices. -/
theorem direction_six_reduction (hh : 0 < h) (he : Even h) (ha : 7 ≤ A.card)
    (hr : ∀ x ∈ A, x^h = 1) (hp : (code u)^h = 1)
    (hn : u ≠ 0) (ho : ‖u‖ ≠ 1) (hg : General (insert (-u) (insert u A))) :
    let W := window A (code u)
    W.card ≤ 840 ∧ (remainder W u).card ≤ 588000 ∧
    3*(remainder A u).card = (seeds A (code u) first).card +
      3*(seeds A (code u) second).card + 3*(remainder W u).card ∧
    (3 ∣ h → 4*A.card ≤ 3*(remainder A u).card + 4*W.card + 20*(h-A.card) ∧
      3*(remainder A u).card + 4*W.card ≤ 4*A.card + 3*(remainder W u).card) := by
  have hs : A ⊆ roots h := fun x hx => (mem_roots hh).mpr (hr x hx)
  have g : Grid (figure A u) A u h := ⟨figure_pair (fun _ hx => roots_unit hh (hs hx))
    hg hn ho,ha,hh,he,hs,(mem_roots hh).mpr hp⟩
  exact ⟨g.rest.1,g.rest.2,g.formula,g.bound⟩

/-- Once the quadratic coefficient and one of finitely many linear
coefficients have been chosen, the error is absolutely bounded. -/
theorem direction_six_linear (hn : 55002 ≤ P.card) (hg : General P)
    (hm : (lines P).card ≤ 2*P.card) (hs : A ⊆ P) (hq : OnConic A)
    (hc : P.card = A.card+2) (he : ∀ X ⊆ P, OnConic X → X.card+2 ≤ P.card) :
    let a := P.card-2
    let f := count P 6
    (∃ b r : ℕ, b ≤ 9 ∧ b%2 = a%2 ∧ r ≤ 10^63 ∧
      8*f+2*(b+1)*a = a^2+b^2+2*b+8*r) ∨
    (∃ k t i j : ℕ, k ≤ 11 ∧ t ≤ 1 ∧ i ≤ 30080 ∧ j ≤ 14113776 ∧
      24*f+(12*k+18)*a+i = 6*a^2+32*t*a+j) :=
  linear_list he hg hs hq hc.le hn hm

/-- All valid pairs of opposite poles on polygon axes give the same count.
The correction depends on a table of at most eight nonzero polygon orders. -/
theorem direction_six_complete (hh : 7 ≤ h) (hv : Even h) (hp : (code u)^h = 1)
    (hn : u ≠ 0) (ho : ‖u‖ ≠ 1) (hg : General (insert (-u) (insert u (roots h)))) :
    let f := count (insert (-u) (insert u (roots h))) 6
    f = Triple.value h ∧ (¬3 ∣ h → f + h/4 = (h/2).choose 2 + (2*(h/4)).choose 2) ∧
    (8 ∣ h → 12*f + 9*h = 3*h^2 + (if 3 ∣ h then 16*h else 0)) := by
  have ht : 0 < h := by omega
  have hu : Phase.UnitSet (roots h) := fun _ hx => roots_unit ht hx
  have g : Grid (figure (roots h) u) (roots h) u h := ⟨figure_pair hu hg hn ho,by rwa [card_roots ht],
    ht,hv,Subset.refl _,(mem_roots ht).mpr hp⟩
  have he := figure_out hu ho
  exact ⟨g.result he,g.formula_without_three he,g.formula_eight he⟩

/-- For at most 2n-5 directions and exactly two exceptions, all extremizers
have the same counts of ordinary and six-point conics. -/
theorem direction_six_extremal (hn : 55002 ≤ P.card) (hg : General P)
    (hm : (lines P).card+5 ≤ 2*P.card) (hs : A ⊆ P) (hq : OnConic A)
    (hc : P.card = A.card+2) (he : ∀ X ⊆ P, OnConic X → X.card+2 ≤ P.card) :
    let h := P.card-2
    Even h ∧ (lines P).card+6 = 2*P.card ∧ count P 6 = Triple.value h ∧
    count P 5 + 6*Triple.value h + h.choose 5 = P.card.choose 5 := by
  obtain ⟨F,u,hv,_,g,ho,ht⟩ := extremal he hg hs hq hc.le hn hm
  have hf := g.result ho
  rw [count_affine] at hf
  have hi := (interval he hg hs hq hc.le hn (by omega)).1
  rw [hf] at hi
  exact ⟨hv.even,ht,hf,hi⟩

/-- The step and second difference require no evaluation of the table. -/
theorem direction_six_periodic (hh : 0 < h) (hv : Even h) :
    Triple.value (h+840) = Triple.value h + 420*h + (if 4 ∣ h then 175770 else 175350) +
      (if 3 ∣ h then 1120 else 0) ∧
    Triple.value (h+1680) + Triple.value h = 2*Triple.value (h+840) + 352800 :=
  ⟨recurrence hh hv,curvature hh hv⟩

end Directions
