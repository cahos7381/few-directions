module

public import Addenda.Limits.FreeRealize

/-!
# Automatic excess two and at least half a polygon of classes
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Cardinal Trace Trace.Generic Trace.Spectrum Trace.Tangencies
open scoped Classical

variable {h : ℕ} {Y : Finset ℂ}

/-- An explicit set of vertices with no short relation produces exactly two extra
    four-sets. All contacts on its axis are usable. -/
theorem direction_six_generic (hh : 40 < h) (hv : Even h) (hy : Y ⊆ roots h)
    (Q : Generic.Independent Y) :
    Trace.axis Y ≠ 0 ∧ code (Trace.axis Y) ∉ roots h ∧ extra (roots h) (code (Trace.axis Y)) = 2 ∧
    blocked h (code (Trace.axis Y)) = ∅ ∧ (family h (Trace.axis Y)).card = h/2 ∧
    (family h (Trace.axis Y) : Set (Set (Finset ℂ))) ⊆
      Spectrum.classes (h+2) 4 (floorCount h + 2) := by
  obtain ⟨hn,g⟩ := marked Q (by omega) hy
  obtain ⟨hs,hc,_⟩ := tangent_classes hh hv hy Q
  exact ⟨hn,outside g Q hv,exact_two hh hv hy Q,never g Q hv,hc,hs⟩

theorem direction_six_four_vertices (ht : 4912 < h / h.gcd 200560490130) :
    exampleSet h ⊆ roots h ∧ Generic.Independent (exampleSet h) := by
  have := Nat.div_le_self h (h.gcd 200560490130)
  exact ⟨example_sub (by omega),example_independent ht⟩

/-- At the first positive even offset, reducing the number of directions by one
    twice gives the continuum, a positive finite number, then zero classes. -/
theorem direction_six_offset_two (hh : 55000 ≤ h) (hv : Even h)
    (ht : 4912 < h / h.gcd 200560490130) :
    let f := (h/2).choose 2 + 2
    Cardinal.mk (Spectrum.classes (h+2) 3 f) = 𝔠 ∧
    (Spectrum.classes (h+2) 4 f).Finite ∧ h/2 ≤ (Spectrum.classes (h+2) 4 f).ncard ∧
    (∃ P, innerPoints P = ∅ ∧ affineClass P ∈ Spectrum.classes (h+2) 4 f) ∧
    ∀ d ≥ 5, Spectrum.classes (h+2) d f = ∅ :=
  Generic.main hh hv (example_sub (by omega)) (example_independent ht)

theorem direction_six_example :
    Cardinal.mk (Spectrum.classes 55004 3 378138752) = 𝔠 ∧
    (Spectrum.classes 55004 4 378138752).Finite ∧
    27501 ≤ (Spectrum.classes 55004 4 378138752).ncard ∧
    (∃ P, innerPoints P = ∅ ∧ affineClass P ∈ Spectrum.classes 55004 4 378138752) ∧
    ∀ d ≥ 5, Spectrum.classes 55004 d 378138752 = ∅ := by
  have instance_at (m : ℕ) (hl : 55000 ≤ m) (hv : Even m) (ht : 4912 < m / m.gcd 200560490130) :
      let f := ((m/2)*(m/2-1))/2 + 2
      Cardinal.mk (Spectrum.classes (m+2) 3 f) = 𝔠 ∧
      (Spectrum.classes (m+2) 4 f).Finite ∧ m/2 ≤ (Spectrum.classes (m+2) 4 f).ncard ∧
      (∃ P, innerPoints P = ∅ ∧ affineClass P ∈ Spectrum.classes (m+2) 4 f) ∧
      ∀ d ≥ 5, Spectrum.classes (m+2) d f = ∅ := by
    have he := direction_six_offset_two hl hv ht
    rw [Nat.choose_two_right] at he
    exact he
  exact instance_at 55002 (by decide) (by decide) (by decide)

end Directions
