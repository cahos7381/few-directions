module

public import Directions.Margin.ChordUniformOddLaw

/-!
# Odd direction counts and the first and second obstructions
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Chord

open scoped Classical Pointwise
variable {P S : Finset ℂ} {s : Finset (ℂ × ℂ)} {h m : ℕ}
variable {x y z w a b g u v : ℂ} {r ρ : ℝ} {F : PlaneMap}

open Turn Turn.Petals Jet RimSpectrum Wiring.Sectors
variable {A G : Finset ℂ}

def oddFrequency (n m : ℕ) : ℕ :=
  if 3 ∣ m ∧ 3*firstOrder n ≤ m then (if 2*m < 3*n then 32 else 56) else 12

theorem principal_odd (hg : General P) (hc : Chief P 2)
    (hn : 2000 ≤ P.card) (hm : 5*(lines P).card ≤ 8*P.card)
    (ho : Odd (lines P).card) (hr : ¬OnRound P) (hw : ¬WithCentre P) :
    BoundedPairs P (oddFrequency P.card (lines P).card) := by
  unfold oddFrequency
  by_cases ht : fits P
  · exact (odd_rooted_pairs ht (by omega) hr ho).increase
      (by split <;> first | decide | split <;> decide)
  rw [ite_eq_left (divisor_lower hn hm hg hc ht)]
  obtain ⟨h,he,hi|hi⟩ := RimSpectrum.obstruction hg hn hm hc ht
  · have hs := (circular_info hn (by omega) hi).1
    rw [he] at ho
    have hh : Odd h := (Nat.odd_mul.mp ho).2
    rw [ite_eq_right (by omega)]
    exact odd_rotated_pairs hi (by omega) hr hh
  exact (odd_centred_pairs hi hw).increase (by split <;> decide)

def OddDistanceLaw (P : Finset ℂ) : Prop :=
  let K := oddFrequency P.card (lines P).card
  BoundedPairs P K ∧ P.card * (P.card-1) ≤ K * (lengths P).card

theorem odd_conic_frequency (hg : General P) (hs : A ⊆ P) (hc : OnConic A)
    (ha : 7*P.card ≤ 8*A.card) (hn : 2000 ≤ P.card)
    (hm : 5*(lines P).card ≤ 8*P.card) (ho : Odd (lines P).card)
    (hr : ¬OnRound P) (hw : ¬WithCentre P) : OddDistanceLaw P := by
  have hp := principal_odd hg (principal_of_large_conic hg hs hc ha hn hm) hn hm ho hr hw
  exact ⟨hp,quadratic_count hp⟩

theorem odd_uniform_frequency :
    ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ P : Finset ℂ, General P → N ≤ P.card →
      ((lines P).card : ℝ) ≤ (3/2+η)*P.card → Odd (lines P).card →
      ¬OnRound P → ¬WithCentre P → OddDistanceLaw P := by
  obtain ⟨η,hη,N,hc⟩ := jamison_uniform_chief
  refine ⟨min η (1/10),lt_min hη (by norm_num),max N 2000,?_⟩
  intro P hg hn hm ho hr hw
  obtain ⟨hn,hn'⟩ := max_le_iff.mp hn
  have hq : InBand η P.card (lines P).card :=
    hm.trans (mul_le_mul_of_nonneg_right (add_le_add_right (min_le_left ..) _) (by positivity))
  have hp := principal_odd hg (hc P hg hn hq) hn' (narrow (min_le_right ..) hm) ho hr hw
  exact ⟨hp,quadratic_count hp⟩

theorem strict_odd_twelve :
    ∃ N : ℕ, ∀ P : Finset ℂ, General P → N ≤ P.card →
      2*(lines P).card+3 < 3*P.card → Odd (lines P).card → ¬OnRound P →
      BoundedPairs P 12 ∧ P.card * (P.card-1) ≤ 12 * (lengths P).card := by
  obtain ⟨N,h⟩ := jamison_sharp_rigidity
  refine ⟨max 1 N,?_⟩
  intro P hg hn hm ho hr
  have hp := odd_rooted_pairs (h P hg (by omega) hm) (by omega) hr ho
  exact ⟨hp,quadratic_count hp⟩

end Chord

end Directions
