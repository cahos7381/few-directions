module

public import Directions.Margin.ChordBoundModels

/-!
# Universal upper bounds on distance frequencies in terms of the point and direction counts
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Chord.Universal

open scoped Classical Pointwise
variable {P S : Finset ℂ} {s : Finset (ℂ × ℂ)} {h m : ℕ}
variable {x y z w a b g u v : ℂ} {r ρ : ℝ} {F : PlaneMap}

open Turn Turn.Petals Jet RimSpectrum Wiring.Sectors
variable {G A : Finset ℂ}

def frequency (n m : ℕ) : ℕ :=
  if 3 ∣ m ∧ 3*n ≤ 2*m then bothBound m
  else if 2*m + 3 = 3*n ∧ Odd m then 32 else alongBound m

theorem frequency_bounds (n m : ℕ) : alongBound m ≤ frequency n m ∧
    frequency n m ≤ 288 := by
  unfold frequency bothBound alongBound acrossBound
  by_cases ho : Odd m <;> simp only [ho,↓reduceIte,and_false] <;> split_ifs <;> decide

theorem frequency_strict {n m : ℕ} (hs : 2*m+3<3*n) :
    frequency n m = alongBound m := by
  unfold frequency
  split_ifs <;> omega

theorem both_triple (h : ℕ) : bothBound (3*h) = bothBound h := by
  have hf : 4 ∣ 3*h ↔ 4 ∣ h := by omega
  have ho : Odd (3*h) ↔ Odd h := by rw [Nat.odd_mul];simp [show Odd 3 by decide]
  simp only [bothBound,alongBound,acrossBound,hf,ho]

theorem frequency_principal (hg : General P) (hc : Chief P 2)
    (hn : 2000 ≤ P.card) (hm : 5*(lines P).card ≤ 8*P.card)
    (hr : ¬OnRound P) (hw : ¬WithCentre P) :
    BoundedPairs P (frequency P.card (lines P).card) := by
  by_cases ht : fits P
  · exact (rooted_bound ht (by omega) hr).increase (frequency_bounds ..).1
  obtain ⟨h,he,hi|hi⟩ := RimSpectrum.obstruction hg hn hm hc ht
  · have hs := (circular_info hn (by omega) hi).1
    rw [he,frequency,ite_eq_left (by omega),both_triple]
    exact rotated_bound hi (by omega) hr
  have hs := (central_info hn (by omega) hi).1
  have ho : Odd (3*h) := Nat.odd_mul.mpr ⟨by decide,hi.1⟩
  apply (odd_centred_pairs hi hw).increase
  rw [he,frequency]
  split
  · simp [bothBound,alongBound,acrossBound,ho]
  rw [ite_eq_left (And.intro (by omega) ho)]

theorem strict_frequency :
    ∃ N : ℕ, ∀ P : Finset ℂ, General P → N ≤ P.card →
      2*(lines P).card+3 < 3*P.card → ¬OnRound P →
      BoundedPairs P (alongBound (lines P).card) ∧
      P.card * (P.card-1) ≤ alongBound (lines P).card * (lengths P).card := by
  obtain ⟨N,h⟩ := jamison_sharp_rigidity
  refine ⟨max 1 N,?_⟩
  intro P hg hn hm hr
  have hp := rooted_bound (h P hg (by omega) hm) (by omega) hr
  exact ⟨hp,quadratic_count hp⟩

end Chord.Universal

end Directions
