module

public import Addenda.Limits.TraceTypes

/-!
# Ordinary conics in point sets with at most twice as many directions as points
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Trace Corners Trim
open scoped Classical

variable {P A V : Finset ℂ} {n k h : ℕ} {u v : ℂ}

/-- A sample-local version of the five-degrees-of-freedom bound of Pach and
Sharir. Neither the coordinate projection nor the sample has to be generic. -/
theorem direction_conic_incidence {ι : Type*} {E : Finset ι} {q : ι → Fin 6 → ℝ}
    (hn : ∀ i ∈ E, q i ≠ 0)
    (hs : ∀ i ∈ E, ∀ j ∈ E, i ≠ j →
      ((P.filter (fun x => eval x (q i) = 0)) ∩ (P.filter (fun x => eval x (q j) = 0))).card ≤ 4) :
    ((∑ i ∈ E, (P.filter (fun x => eval x (q i) = 0)).card)-1280*(P.card+E.card))^9 ≤
      8192^9*P.card^5*E.card^8 :=
  Sweep.Ordinary.incidence (E := E) (O := P) (q := q) ⟨hn,hs⟩

/-- Full traces of nondegenerate conics with at least five sample points. -/
theorem direction_rich_conics (P : Finset ℂ) (k : ℕ) :
    k*(rich P k).card ≤ 5120*P.card ∨ k^9*(rich P k).card ≤ 32768^9*P.card^5 :=
  rich_bound P k

/-- A four-subset of an arbitrary regular polygon is completed to a conic
by two prescribed off-circle points in only quadratically many ways. -/
theorem direction_four_on_polygon (hh : 0 < h) (ha : ∀ z ∈ A, z^h = 1)
    (hu : ‖u‖ ≠ 1) (hv : ‖v‖ ≠ 1) (hn : u ≠ v) (hg : General (insert v (insert u A))) :
    6*((powersetCard 4 A).filter (fun X => OnConic (insert v (insert u X)))).card ≤ 5*A.card^2 := by
  have hs : A ⊆ roots h := fun z hz => (mem_roots hh).mpr (ha z hz)
  exact Trace.Pair.quads (O := insert v (insert u A)) (u := u) (v := v)
    ⟨hg,(subset_insert ..).trans (subset_insert ..),fun _ hx => roots_unit hh (hs hx),
      mem_insert_of_mem (mem_insert_self ..),mem_insert_self ..,hn,hu,hv⟩ hh hs

/-- An exact formula for every circle sample plus an opposite pair, even
without any bound on the number of directions. -/
theorem direction_six_trace (ha : 7 ≤ A.card) (hu : ∀ z ∈ A, ‖z‖ = 1)
    (hn : u ≠ 0) (ho : ‖u‖ ≠ 1) (hg : General (insert (-u) (insert u A))) :
    let Q := insert (-u) (insert u A)
    count Q 5 + 6*count Q 6 + A.card.choose 5 = (A.card+2).choose 5 ∧
    count Q 6 = (diameters A).card.choose 2 + extra A (code u) :=
  (figures hu ha hg hn ho).2

theorem direction_ordinary_two (hn : 55002 ≤ P.card) (hg : General P)
    (hm : 10*(lines P).card+63 ≤ 21*P.card)
    (hs : A ⊆ P) (hq : OnConic A) (hc : P.card = A.card+2)
    (he : ∀ X ⊆ P, OnConic X → X.card+2 ≤ P.card) :
    count P 5 + 6*count P 6 + (P.card-2).choose 5 = P.card.choose 5 ∧
    6*count P 6 ≤ 5*(P.card-2)^2 ∧
    ∃ s, 4*P.card ≤ 4*s+(lines P).card+24 ∧ 2*s+2 ≤ P.card ∧ s.choose 2 ≤ count P 6 :=
  interval he hg hs hq hc.le hn hm

/-- One of the convex subset bounds suffices for the entire trichotomy. -/
theorem direction_ordinary (hn : 0 < P.card) (hs : V ⊆ P)
    (hg : ∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → x ≠ z → y ≠ z →
      ¬ Collinear ℝ ({x,y,z} : Set ℂ))
    (hv : ∀ x ∈ V, x ∈ (convexHull ℝ (V : Set ℂ)).extremePoints ℝ)
    (ht : (60000 ≤ P.card ∧ V.card+1 = P.card) ∨ 10^15*P.card^3 ≤ V.card^4 ∨
      10^30*P.card^5 ≤ V.card^7 ∨ 10^94*P.card^7 ≤ V.card^10)
    (hm : {L : Submodule ℝ ℂ | ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧
      L = Submodule.span ℝ ({x-y} : Set ℂ)}.ncard ≤ 2*P.card) :
    (OnConic P ∧ count P 5 = 0 ∧ count P 6 = 0) ∨
    (¬OnConic P ∧ (∃ A ⊆ P, OnConic A ∧ P.card = A.card+1) ∧
      count P 5 = (P.card-1).choose 4 ∧ count P 6 = 0) ∨
    ((∀ A ⊆ P, OnConic A → A.card+2 ≤ P.card) ∧ (P.card-1).choose 4 < count P 5 ∧
      count P 5 + 6*count P 6 + (P.card-2).choose 5 = P.card.choose 5 ∧
      ((P.card-12)/2).choose 2 ≤ count P 6 ∧ 6*count P 6 ≤ 5*(P.card-2)^2) := by
  rw [lines_as_set,Set.ncard_coe_finset] at hm
  rcases from_convex hg hn hm hs hv ht with h|⟨h,h₁,h₂,h₃⟩|h
  · exact Or.inl h
  · refine Or.inr (Or.inl ⟨h,?_,h₂,h₃⟩)
    unfold twoAway at h₁
    push Not at h₁
    obtain ⟨X,hx,ht,hc⟩ := h₁
    have hl : X.card < P.card := lt_of_not_ge (fun he => h ((eq_of_subset_of_card_le hx he) ▸ ht))
    exact ⟨X,hx,ht,by omega⟩
  exact Or.inr (Or.inr h)

/-- Constructions for both parities with the optimal leading coefficient
1/8 in the lower bound for the number of six-point conics. -/
theorem direction_ordinary_examples (hn : 9 ≤ n) :
    ∃ P A : Finset ℂ, P.card = n ∧ General P ∧ A ⊆ P ∧ OnConic A ∧
      P.card = A.card+2 ∧ (∀ X ⊆ P, OnConic X → X.card+2 ≤ P.card) ∧
      (lines P).card+3 = 2*n+2*(n%2) ∧ count P 6 = ((n-2)/2).choose 2 ∧
      count P 5 + 6*((n-2)/2).choose 2 + (n-2).choose 5 = n.choose 5 := sharp hn

end Directions
