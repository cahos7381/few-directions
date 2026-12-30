module

public import Addenda.Angles.ChordRim28Bound
public import Directions.JamisonExplicitMargin

/-!
# Three odd-order distance caps in the full explicit interval
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Chord.RotatedRim

open scoped Classical Pointwise
variable {P S : Finset ℂ} {s : Finset (ℂ × ℂ)} {h m k : ℕ}
variable {x y z w a b g u v : ℂ} {r ρ : ℝ} {F : PlaneMap}
open Turn Turn.Petals Jet RimSpectrum Wiring.Sectors
variable {G A : Finset ℂ}

open Four

def bound (k n m : ℕ) : ℕ :=
  if 3 ∣ m ∧ 3*firstOrder n ≤ m then (if 2*m < 3*n then 10 else 2*k+16) else k

theorem principal (hl : Five.Limit k) (hk : k ≤ 10) (hg : General P) (hc : Chief P 2)
    (hn : 2000 ≤ P.card) (hm : 5*(lines P).card ≤ 8*P.card)
    (ho : Odd (lines P).card) (hr : ¬OnRound P) (hw : ¬WithCentre P) :
    BoundedPairs P (2 * bound k P.card (lines P).card) := by
  unfold bound
  by_cases ht : fits P
  · exact (Five.rooted hl ht (by omega) hr ho).increase (by split_ifs <;> omega)
  rw [ite_eq_left (divisor_lower hn hm hg hc ht)]
  obtain ⟨h,he,hi|hi⟩ := RimSpectrum.obstruction hg hn hm hc ht
  · have hs := (circular_info hn (by omega) hi).1
    rw [he] at ho
    have hh : Odd h := (Nat.odd_mul.mp ho).2
    rw [ite_eq_right (by omega)]
    exact (Five.rotated hl hi (by omega) hr hh).increase (by omega)
  exact (odd_centred_pairs hi hw).increase (by split <;> omega)

theorem explicit (hl : Five.Limit k) (hk : k ≤ 10) :
    ∃ N : ℕ, ∀ P : Finset ℂ, General P → N ≤ P.card →
      500*(lines P).card ≤ 751*P.card → Odd (lines P).card → ¬OnRound P → ¬WithCentre P →
      (∀ r : ℝ, 0 < r → (unordered P r).card ≤ bound k P.card (lines P).card) ∧
        P.card * (P.card-1) ≤ 2 * bound k P.card (lines P).card * (lengths P).card := by
  obtain ⟨N,h⟩ := jamison_principal_1502
  refine ⟨max N 2000,?_⟩
  intro P hg hn hm ho hr hw
  obtain ⟨hn,hn'⟩ := max_le_iff.mp hn
  have hb := BandGap.Breeze.band.mpr hm
  have hq : ((lines P).card:ℝ) ≤ 1.502 * P.card := by
    simpa only [InBand,show (3/2+1/500 : ℝ) = 1.502 by norm_num] using hb
  have hp := principal hl hk hg (h P hg hn hq) hn' (RimSpectrum.narrow (by norm_num) hb) ho hr hw
  refine ⟨?_,quadratic_count hp⟩
  intro r hpos
  have hu := hp r hpos
  rw [count_twice] at hu
  omega

end Chord.RotatedRim

end Directions
