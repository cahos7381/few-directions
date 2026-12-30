module

public import Addenda.Counting.SpectParity

/-!
# Finiteness and continuum for prescribed direction and six-point counts
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Cardinal Trace Trace.Spectrum
open scoped Classical

variable {n h d m : ℕ}

/-- For three or more missing directions the criterion has no intermediate cardinals. -/
theorem direction_six_infinite (hn : 55002 ≤ n) (hd : 3 ≤ d) :
    (Cardinal.mk (Spectrum.classes n d m) = 𝔠 ↔ Even n ∧ m ∈ Spectrum.allowed (n-2) d) ∧
    ((Spectrum.classes n d m).Finite ↔ ¬(Even n ∧ m ∈ Spectrum.allowed (n-2) d)) :=
  criterion hn hd

/-- Even before fixing either statistic, all exceptional classes belong to one finite list. -/
theorem direction_six_catalogue (hn : 55002 ≤ n) (hd : 3 ≤ d) {D : Set (Finset ℂ)}
    (hD : D ∈ Spectrum.classes n d m) :
    (Even n ∧ m ∈ Spectrum.allowed (n-2) d) ∨ D ∈ Spectrum.catalogue n := exhaustive hn hd hD

/-- At precisely 2n−4 directions there are exactly two continuum fibres for even n. -/
theorem direction_six_dual (hn : 55002 ≤ n) (hv : Even n) :
    (highLow (n-2)).card = 2 ∧
    (Cardinal.mk (Spectrum.classes n 4 m) = 𝔠 ↔
      m = ((n-2)/2).choose 2 ∨ m = Triple.value (n-2)) := by
  refine ⟨dual (by omega),?_⟩
  rw [(criterion hn (by decide : 3 ≤ 4)).1,and_iff_right hv]
  simp [Spectrum.allowed,highLow,floorCount]

/-- At 2n−3 directions the free values are given by grouping four-sets by their axes. -/
theorem direction_six_variants (hn : 55002 ≤ n) (hv : Even n) :
    (Cardinal.mk (Spectrum.classes n 3 m) = 𝔠 ↔ m ∈ variants (n-2)) ∧
    (m ∈ variants (n-2) → ∃ r, Even r ∧ r ≤ 10^63 ∧ m = ((n-2)/2).choose 2+r) := by
  rw [(criterion hn (by decide : 3 ≤ 3)).1,and_iff_right hv]
  have he : Even (n-2) := by rw [Nat.even_iff] at hv ⊢;omega
  exact ⟨by simp [Spectrum.allowed],Spectrum.restricted (by omega) he⟩

end Directions
