module

public import Addenda.Configurations.AxisBands

/-!
# Two leading coefficients for six-point traces for almost coconic samples
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Trace Trim Corners
open scoped Classical

variable {P A : Finset ℂ} {n h : ℕ} {u : ℂ}

/-- Two chord matchings count all the six-point conics except an explicit
remainder. The last matching corrects their overlap, without division. -/
theorem direction_six_matchings (ha : 7 ≤ A.card) (hu : ∀ x ∈ A, ‖x‖ = 1)
    (hn : u ≠ 0) (ho : ‖u‖ ≠ 1) (hg : General (insert (-u) (insert u A))) :
    2*count (insert (-u) (insert u A)) 6 + (edges (core A) (code u)).card =
      2*((diameters A).card.choose 2 + (edges A (code u)).card.choose 2 + (remainder A u).card) :=
  (figure_pair hu hg hn ho).decompose_core ha (figure_out hu ho)

/-- For a polygon direction and an even polygon, the remainder is linear,
and vanishes identically when the order is coprime to three. -/
theorem direction_six_old (hh : 0 < h) (he : Even h) (ha : 7 ≤ A.card)
    (hr : ∀ x ∈ A, x^h = 1) (hp : (code u)^h = 1)
    (hn : u ≠ 0) (ho : ‖u‖ ≠ 1) (hg : General (insert (-u) (insert u A))) :
    (remainder A u).card ≤ 352800*A.card ∧ (Nat.Coprime 3 h → remainder A u = ∅) ∧
    2*A.card ≤ 2*(edges A (code u)).card+h+2 ∧ 4*(Trace.overlap A (code u)).card ≤ A.card := by
  have hs : A ⊆ roots h := fun x hx => (mem_roots hh).mpr (hr x hx)
  have ht := (mem_roots hh).mpr hp
  have q := figure_pair (A := A) (fun _ hx => roots_unit hh (hs hx)) hg hn ho
  exact ⟨q.linear_old ha hh he hs ht,q.no_remainder (by omega) hh hs ht,
    edge_defect hh he hs ht,q.overlap_cap⟩

/-- Outside the polygon directions even the number of vertices used by
any noncentral six-point trace is bounded independently of the order. -/
theorem direction_six_new (hh : 0 < h) (he : Even h) (ha : 7 ≤ A.card)
    (hr : ∀ x ∈ A, x^h = 1) (hp : (code u)^h ≠ 1)
    (hn : u ≠ 0) (ho : ‖u‖ ≠ 1) (hg : General (insert (-u) (insert u A))) :
    count (insert (-u) (insert u A)) 6 = (diameters A).card.choose 2 + (remainder A u).card ∧
    (Atoms.vertices A u).card ≤ 10^37 ∧
    (remainder A u).card ≤ min (10^26*A.card) (10^63) := by
  have hs : A ⊆ roots h := fun x hx => (mem_roots hh).mpr (hr x hx)
  have ht := (mem_roots hh).not.mpr hp
  have hu : Phase.UnitSet A := fun _ hx => roots_unit hh (hs hx)
  have q := figure_pair hu hg hn ho
  obtain ⟨h₁,h₂⟩ := Atoms.absolute q ha hh he hs ht
  exact ⟨q.new_axis ha (figure_out hu ho) hh he hs ht,h₁,le_min (q.linear ha hh hs) h₂⟩

/-- Exactly two exceptions to a conic and at most 2n directions force
the leading coefficient to lie in {1/8, 1/4}, with explicit finite errors. -/
theorem direction_six_bands (hn : 55002 ≤ P.card) (hg : General P)
    (hm : (lines P).card ≤ 2*P.card) (hs : A ⊆ P) (hq : OnConic A)
    (hc : P.card = A.card+2) (he : ∀ X ⊆ P, OnConic X → X.card+2 ≤ P.card) :
    let a := P.card-2
    let f := count P 6
    (a^2 ≤ 8*f + 20*a ∧ 8*f ≤ a^2 + 8*10^26*a ∧
      ∃ s r : ℕ, 2*s+2 ≤ P.card ∧ P.card ≤ 2*s+11 ∧ r ≤ 10^63 ∧ f = s.choose 2 + r) ∨
      (a^2 ≤ 4*f + 25*a ∧ 4*f ≤ a^2 + 1411200*a) := by
  rcases gap he hg hs hq hc.le hn hm with ⟨⟨h₁,h₂⟩,h₃⟩|h
  · exact Or.inl ⟨h₁,h₂,h₃⟩
  exact Or.inr h

/-- Together with direction_ordinary_examples this realizes both bands
in every size. The construction has 2n-6 directions for even n. -/
theorem direction_six_upper_example (hn : 9 ≤ n) :
    ∃ P A : Finset ℂ, P.card = n ∧ General P ∧ A ⊆ P ∧ OnConic A ∧
      P.card = A.card+2 ∧ (∀ X ⊆ P, OnConic X → X.card+2 ≤ P.card) ∧
      (lines P).card+6 = 2*n+2*(n%2) ∧ highBand (n-2) (count P 6) ∧
      count P 5 + 6*count P 6 + (n-2).choose 5 = n.choose 5 := example_high hn

end Directions
