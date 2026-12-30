/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Incidence.ArbitraryThirty

/-!
# Seven concurrent chords of a regular thirty-gon
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

open Chord

namespace Wheel.Seven

open Thirty
variable {z : ℂ} {k : ℕ}

theorem chord0 (hz : IsPrimitiveRoot z 30) :
    Through (z^6-z^9) (z^0) (z^15) := by
  have hh := half hz
  have hf := phi hz
  rw [Through,conjugate hz (show 9 + 6 = 15 by decide)]
  linear_combination (-z^9+z^6-1) * hh

theorem chord1 (hz : IsPrimitiveRoot z 30) :
    Through (z^6-z^9) (z^1) (z^19) := by
  have hh := half hz
  have hf := phi hz
  rw [Through,conjugate hz (show 9 + 6 = 15 by decide)]
  linear_combination (-z^14+z^11-z^4) * hh + (z^6-z^5+z^4-z^3+z^2-z) * hf

theorem chord2 (hz : IsPrimitiveRoot z 30) :
    Through (z^6-z^9) (z^2) (z^22) := by
  have hh := half hz
  have hf := phi hz
  rw [Through,conjugate hz (show 9 + 6 = 15 by decide)]
  linear_combination (-z^18+z^15-z^7+z^3-1) * hh + (-z+1) * hf

theorem chord3 (hz : IsPrimitiveRoot z 30) :
    Through (z^6-z^9) (z^3) (z^24) := by
  have hh := half hz
  have hf := phi hz
  rw [Through,conjugate hz (show 9 + 6 = 15 by decide)]
  linear_combination (-z^21+z^18-z^9+z^6-z^3) * hh

theorem chord6 (hz : IsPrimitiveRoot z 30) :
    Through (z^6-z^9) (z^6) (z^27) := by
  have hh := half hz
  have hf := phi hz
  rw [Through,conjugate hz (show 9 + 6 = 15 by decide)]
  linear_combination (-z^27+z^24-z^9) * hh

theorem chord8 (hz : IsPrimitiveRoot z 30) :
    Through (z^6-z^9) (z^8) (z^28) := by
  have hh := half hz
  have hf := phi hz
  rw [Through,conjugate hz (show 9 + 6 = 15 by decide)]
  linear_combination (-z^30+z^27+z^15-z^13-z^12-1) * hh + (z^5+z^2-z+1) * hf

theorem chord11 (hz : IsPrimitiveRoot z 30) :
    Through (z^6-z^9) (z^11) (z^29) := by
  have hh := half hz
  have hf := phi hz
  rw [Through,conjugate hz (show 9 + 6 = 15 by decide)]
  linear_combination (-z^34+z^31+z^19-z^16-z^14-z^4+z) * hh + (z^6-z^5+z^4-z^3+z^2-z) * hf

theorem valid (hz : IsPrimitiveRoot z 30) (hk : 0 < k) :
    Valid (30*k) (z^6-z^9) :=
  Thirty.valid hz hk (b := 6) (c := 0) (by decide) (by decide) (by decide) (by decide)

/-- Exponents of the 14 vertices of the thirty-gon lying on these seven chords. -/
def exponents : Finset ℕ := {0,15,1,19,2,22,3,24,6,27,8,28,11,29}

theorem count_ends (hz : IsPrimitiveRoot z 30) (hk : 0 < k) :
    14 ≤ (ends (30*k) (z^6-z^9)).card := by
  have v := valid hz hk
  have he : ∀ i ∈ exponents, i < 30 := by decide
  have hi : Set.InjOn (z^·) ↑exponents := fun _ h _ h' => hz.pow_inj (he _ h) (he _ h')
  rw [←show exponents.card = 14 by decide,←card_image_of_injOn hi]
  apply card_le_card
  apply image_subset_iff.mpr
  intro i hx
  simp only [exponents,mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact v.end_of_through (roots_mem hz hk 0) (roots_mem hz hk 15) (chord0 hz)
  · exact v.end_of_through (roots_mem hz hk 15) (roots_mem hz hk 0) (chord0 hz).swap
  · exact v.end_of_through (roots_mem hz hk 1) (roots_mem hz hk 19) (chord1 hz)
  · exact v.end_of_through (roots_mem hz hk 19) (roots_mem hz hk 1) (chord1 hz).swap
  · exact v.end_of_through (roots_mem hz hk 2) (roots_mem hz hk 22) (chord2 hz)
  · exact v.end_of_through (roots_mem hz hk 22) (roots_mem hz hk 2) (chord2 hz).swap
  · exact v.end_of_through (roots_mem hz hk 3) (roots_mem hz hk 24) (chord3 hz)
  · exact v.end_of_through (roots_mem hz hk 24) (roots_mem hz hk 3) (chord3 hz).swap
  · exact v.end_of_through (roots_mem hz hk 6) (roots_mem hz hk 27) (chord6 hz)
  · exact v.end_of_through (roots_mem hz hk 27) (roots_mem hz hk 6) (chord6 hz).swap
  · exact v.end_of_through (roots_mem hz hk 8) (roots_mem hz hk 28) (chord8 hz)
  · exact v.end_of_through (roots_mem hz hk 28) (roots_mem hz hk 8) (chord8 hz).swap
  · exact v.end_of_through (roots_mem hz hk 11) (roots_mem hz hk 29) (chord11 hz)
  · exact v.end_of_through (roots_mem hz hk 29) (roots_mem hz hk 11) (chord11 hz).swap

end Wheel.Seven

/-- The regular 30k-gon, the two opposite seven-chord intersections and its centre. -/
theorem Wheel.seven {k : ℕ} (hk : 0 < k) :
    ∃ P : Finset ℂ, P.card = 30*k+3 ∧ LineBound P 5 ∧
      (lines P).card+20 ≤ 2*P.card ∧
      (∀ Y ⊆ P, OnConic Y → Y.card+3 ≤ P.card) ∧ ¬ EllipseOrCentre P := by
  let z := Apex.edge 30
  have hz : IsPrimitiveRoot z 30 := Apex.edge_root (by decide)
  have v := Wheel.Seven.valid hz hk
  refine ⟨_,v.size,v.five,?_,?_,v.nonellipse⟩
  · have hf := v.count
    have hh := Wheel.Seven.count_ends hz hk
    rw [v.size]
    omega
  intro Y hs he
  rw [v.size]
  exact Nat.add_le_add_right (v.largest hs he) _

end Directions.BandGap.Lift

