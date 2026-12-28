module

public import Directions.Margin.ChordFourEdges

/-!
# Uniform ordered multiplicity below 265 with refinements by direction parity
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Chord.Four

open scoped Classical Pointwise
variable {P S : Finset ℂ} {s : Finset (ℂ × ℂ)} {h m : ℕ}
variable {x y z w a b g u v : ℂ} {r ρ : ℝ} {F : PlaneMap}

open Turn Turn.Petals Jet RimSpectrum Wiring.Sectors
variable {G A : Finset ℂ}

open Universal hiding frequency frequency_bounds FrequencyLaw frequency_principal principal_frequency_law conic_frequency_law uniform_frequency_law


def quota (n m : ℕ) := min (Universal.frequency n m) 264

theorem quota_bounds (n m : ℕ) : Universal.alongBound m ≤ quota n m ∧ quota n m ≤ 264 :=
  ⟨le_min (Universal.frequency_bounds n m).1 ((along_bound_le m).trans (by decide)),
    min_le_right ..⟩

theorem capped (hg : General P) (hc : Chief P 2)
    (hn : 2000 ≤ P.card) (hm : 5*(lines P).card ≤ 8*P.card)
    (hr : ¬OnRound P) (hw : ¬WithCentre P) :
    BoundedPairs P (quota P.card (lines P).card) := by
  have hq := Universal.frequency_principal hg hc hn hm hr hw
  by_cases ht : fits P
  · exact (Universal.rooted_bound ht (by omega) hr).increase (quota_bounds ..).1
  obtain ⟨h,he,hi|hi⟩ := RimSpectrum.obstruction hg hn hm hc ht
  · exact fun _ hpos => le_min (hq _ hpos) (rotated hi (by omega) hr _ hpos)
  exact fun _ hpos => le_min (hq _ hpos) ((odd_centred_pairs hi hw _ hpos).trans (by decide))

def CappedLaw (P : Finset ℂ) : Prop :=
  let m := (lines P).card
  let D := (lengths P).card
  (D = m/2 ↔ OnRound P) ∧ (D = m/2+1 ↔ WithCentre P) ∧
    (D < P.card ↔ OnRound P ∨ WithCentre P) ∧
    (¬ OnRound P → ¬ WithCentre P → ThinCircles P ∧ BoundedPairs P (quota P.card m) ∧
      P.card * (P.card-1) ≤ (quota P.card m) * D) ∧
    P.card/2 ≤ D ∧ (D = P.card/2 ↔ Extremal P)

theorem chief_law (hg : General P) (hc : Chief P 2)
    (hn : 2000 ≤ P.card) (hm : 5*(lines P).card ≤ 8*P.card) : CappedLaw P := by
  obtain ⟨ha,hb,he,hq,hl,ht⟩ := principal_law hg hc hn hm
  refine ⟨ha,hb,he,?_,hl,ht⟩
  intro hr hw
  have hp := capped hg hc hn hm hr hw
  exact ⟨(hq hr hw).1,hp,quadratic_count hp⟩

theorem conic_capped (hg : General P) (hs : A ⊆ P) (hc : OnConic A)
    (ha : 7*P.card ≤ 8*A.card) (hn : 2000 ≤ P.card)
    (hm : 5*(lines P).card ≤ 8*P.card) : CappedLaw P :=
  chief_law hg (principal_of_large_conic hg hs hc ha hn hm) hn hm

theorem uniform_capped :
    ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ P : Finset ℂ, General P → N ≤ P.card →
      ((lines P).card : ℝ) ≤ (3/2+η)*P.card → CappedLaw P := by
  obtain ⟨η,hη,N,hc⟩ := jamison_uniform_chief
  refine ⟨min η (1/10),lt_min hη (by norm_num),max N 2000,?_⟩
  intro P hg hn hm
  obtain ⟨hn,hn'⟩ := max_le_iff.mp hn
  have hq : InBand η P.card (lines P).card :=
    hm.trans (mul_le_mul_of_nonneg_right (add_le_add_right (min_le_left ..) _) (by positivity))
  exact chief_law hg (hc P hg hn hq) hn' (narrow (min_le_right ..) hm)

end Chord.Four

end Directions
