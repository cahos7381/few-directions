/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Incidence.ArbitraryThirty

/-!
# Six concurrent chords of a regular thirty-gon
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

open Chord

namespace Wheel.Six

open Thirty
variable {z : ℂ} {k : ℕ}

theorem chord0 (hz : IsPrimitiveRoot z 30) :
    Through (z^6-z^10) (z^0) (z^11) := by
  have hh := half hz
  have hf := phi hz
  rw [Through,conjugate hz (show 10 + 5 = 15 by decide)]
  linear_combination (-z^5+z) * hh + (-z^3-1) * hf

theorem chord1 (hz : IsPrimitiveRoot z 30) :
    Through (z^6-z^10) (z^1) (z^20) := by
  have hh := half hz
  have hf := phi hz
  rw [Through,conjugate hz (show 10 + 5 = 15 by decide)]
  linear_combination (-z^15+z^11-z^5+1) * hh + (-z^3-1) * hf

theorem chord2 (hz : IsPrimitiveRoot z 30) :
    Through (z^6-z^10) (z^2) (z^25) := by
  have hh := half hz
  have hf := phi hz
  rw [Through,conjugate hz (show 10 + 5 = 15 by decide)]
  linear_combination (-z^21+z^17-z^10+z^6-z^2) * hh

theorem chord3 (hz : IsPrimitiveRoot z 30) :
    Through (z^6-z^10) (z^3) (z^27) := by
  have hh := half hz
  have hf := phi hz
  rw [Through,conjugate hz (show 10 + 5 = 15 by decide)]
  linear_combination (-z^24+z^20-z^12+z^9-z^5) * hh + (z^4-z^3) * hf

theorem chord4 (hz : IsPrimitiveRoot z 30) :
    Through (z^6-z^10) (z^4) (z^28) := by
  have hh := half hz
  have hf := phi hz
  rw [Through,conjugate hz (show 10 + 5 = 15 by decide)]
  linear_combination (-z^26+z^22-z^13+z^11-z^7) * hh + (z^5-z^4) * hf

theorem chord6 (hz : IsPrimitiveRoot z 30) :
    Through (z^6-z^10) (z^6) (z^29) := by
  have hh := half hz
  have hf := phi hz
  rw [Through,conjugate hz (show 10 + 5 = 15 by decide)]
  linear_combination (-z^29+z^25-z^10) * hh

theorem valid (hz : IsPrimitiveRoot z 30) (hk : 0 < k) :
    Valid (30*k) (z^6-z^10) :=
  Thirty.valid hz hk (b := 5) (c := 1) (by decide) (by decide) (by decide) (by decide)

/-- Exponents of the 12 vertices of the thirty-gon lying on these six chords. -/
def exponents : Finset ℕ := {0,11,1,20,2,25,3,27,4,28,6,29}

theorem count_ends (hz : IsPrimitiveRoot z 30) (hk : 0 < k) :
    12 ≤ (ends (30*k) (z^6-z^10)).card := by
  have v := valid hz hk
  have he : ∀ i ∈ exponents, i < 30 := by decide
  have hi : Set.InjOn (z^·) ↑exponents := fun _ h _ h' => hz.pow_inj (he _ h) (he _ h')
  rw [←show exponents.card = 12 by decide,←card_image_of_injOn hi]
  apply card_le_card
  apply image_subset_iff.mpr
  intro i hx
  simp only [exponents,mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact v.end_of_through (roots_mem hz hk 0) (roots_mem hz hk 11) (chord0 hz)
  · exact v.end_of_through (roots_mem hz hk 11) (roots_mem hz hk 0) (chord0 hz).swap
  · exact v.end_of_through (roots_mem hz hk 1) (roots_mem hz hk 20) (chord1 hz)
  · exact v.end_of_through (roots_mem hz hk 20) (roots_mem hz hk 1) (chord1 hz).swap
  · exact v.end_of_through (roots_mem hz hk 2) (roots_mem hz hk 25) (chord2 hz)
  · exact v.end_of_through (roots_mem hz hk 25) (roots_mem hz hk 2) (chord2 hz).swap
  · exact v.end_of_through (roots_mem hz hk 3) (roots_mem hz hk 27) (chord3 hz)
  · exact v.end_of_through (roots_mem hz hk 27) (roots_mem hz hk 3) (chord3 hz).swap
  · exact v.end_of_through (roots_mem hz hk 4) (roots_mem hz hk 28) (chord4 hz)
  · exact v.end_of_through (roots_mem hz hk 28) (roots_mem hz hk 4) (chord4 hz).swap
  · exact v.end_of_through (roots_mem hz hk 6) (roots_mem hz hk 29) (chord6 hz)
  · exact v.end_of_through (roots_mem hz hk 29) (roots_mem hz hk 6) (chord6 hz).swap

theorem three (hz : IsPrimitiveRoot z 30) (ho : Odd k) :
    LineBound (points (30*k) (z^6-z^10)) 3 := by
  rw [Nat.odd_iff] at ho
  have v := valid hz (show 0 < k by omega)
  apply v.three (m := 15*k) (by omega)
  have hs : code (z^6-z^10) = z := by
    rw [code,div_eq_iff (by simpa only [map_ne_zero] using v.nz :
      (starRingEnd ℂ) (z^6-z^10) ≠ 0),conjugate hz (show 10 + 5 = 15 by decide)]
    ring
  rw [hs]
  intro h
  have := hz.dvd_of_pow_eq_one _ h
  omega

end Wheel.Six

/-- The regular 30k-gon, the two opposite six-chord intersections and its centre. -/
theorem Wheel.six {k : ℕ} (hk : 0 < k) (ho : Odd k) :
    ∃ P : Finset ℂ, P.card = 30*k+3 ∧ LineBound P 3 ∧
      (lines P).card+18 ≤ 2*P.card ∧
      (∀ Y ⊆ P, OnConic Y → Y.card+3 ≤ P.card) ∧ ¬ EllipseOrCentre P := by
  let z := Apex.edge 30
  have hz : IsPrimitiveRoot z 30 := Apex.edge_root (by decide)
  have v := Wheel.Six.valid hz hk
  refine ⟨_,v.size,Wheel.Six.three hz ho,?_,?_,v.nonellipse⟩
  · have hf := v.count
    have hh := Wheel.Six.count_ends hz hk
    rw [v.size]
    omega
  intro Y hs he
  rw [v.size]
  exact Nat.add_le_add_right (v.largest hs he) _

end Directions.BandGap.Lift

