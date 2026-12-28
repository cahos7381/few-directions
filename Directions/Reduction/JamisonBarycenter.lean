module

public import Directions.Reduction.BarySingle

/-!
# A common barycenter at the least possible direction occupancy
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open scoped Classical Pointwise
open Wiring Turn Jet
variable {P S : Finset ℂ} {n m i j k h r N : ℕ} {g : ℂ} {F : PlaneMap}

open Bary

variable {A B : Finset ℂ} {t u : ℝ} {D : Finset ℝ} {x y a b : ℂ}

/-- The bound counts both endpoints of every pair. -/
theorem jamison_endpoint_count (hp : Regular P) (hn : 0 < P.card)
    (hr : r + 2*(lines P).card+3 = 3*P.card) (ht : t ∈ slopeSet P) :
    r+1 ≤ (activeSet P t).card :=
  order hp ((index_iff hp hn).mpr hr) ht

theorem jamison_minimum_barycenter (hp : Regular P) (hn : 0 < P.card)
    (hr : r + 2*(lines P).card+3 = 3*P.card)
    (ht : t ∈ slopeSet P) (hu : u ∈ slopeSet P)
    (ha : (activeSet P t).card = r+1) (hb : (activeSet P u).card = r+1) :
    (∑ x ∈ activeSet P t, x) = (∑ x ∈ activeSet P u, x) ∧
      (activeSet P t \ activeSet P u).card ≠ 1 := by
  have hi := (index_iff hp hn).mpr hr
  exact ⟨common hp hi ht hu ha hb,minimum_set hp hi ht ha hu hb⟩

theorem jamison_single_midpoint (hp : Regular P) (hn : 0 < P.card)
    (hs : 2*(lines P).card+3 < 3*P.card) (ht : t ∈ slopeSet P) (hu : u ∈ slopeSet P)
    (hne : x ≠ y) (hab : a ≠ b) (hc : activeSet P t = {x,y}) (hc' : activeSet P u = {a,b}) :
    2*(lines P).card+4 = 3*P.card ∧ x+y = a+b := by
  have he := (index_iff hp hn).mp (two hp hn hs ht (by simp [hc,hne]))
  exact ⟨by omega,single_mean hp hn hs ht hu hne hab hc hc'⟩

theorem jamison_endpoint_budget (hp : Regular P) (hn : 0 < P.card)
    (hr : r + 2*(lines P).card+3 = 3*P.card)
    (hd : D ⊆ slopeSet P) (hs : S ⊆ P) (hc : inside P S D)
    (ht : t ∈ D) (hx : x ∈ activeSet P t) :
    r+1+2*(D.filter (fun u => x ∉ activeSet P u)).card ≤ S.card :=
  priced hp ((index_iff hp hn).mpr hr) hd hs hc ht hx

theorem jamison_barycenter_after (hp : Regular P) (hn : 0 < P.card)
    (hr : r + 2*(lines P).card+3 = 3*P.card)
    (hd : D ⊆ slopeSet P) (hc : inside P A D)
    (hs : A ⊆ S) (hsp : S ⊆ P) (ht : t ∈ slopeSet P) (ha : activeSet P t ⊆ S)
    (hx : x ∈ activeSet P t) (hxa : x ∉ A)
    (hl : S.card = r+2*D.card+1)
    (hs' : A ⊆ B) (hu : u ∈ slopeSet P) (ha' : activeSet P u ⊆ B)
    (ho : u ∉ D) (hn' : B.card = r+2*D.card+1) :
    ∑ z ∈ S, z = ∑ z ∈ B, z :=
  common_after hp ((index_iff hp hn).mpr hr) hd hc hs hsp ht ha hx hxa hl hs' hu ha' ho hn'

end Directions
