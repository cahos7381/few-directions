module

public import Directions.Margin.ChordUniformRestriction

/-!
# Explicit distance classification and the extremal equality problem on a large conic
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
variable {A : Finset ℂ}

def DistanceLaw (P : Finset ℂ) : Prop :=
  let m := (lines P).card
  let D := (lengths P).card
  (D = m/2 ↔ OnRound P) ∧ (D = m/2+1 ↔ WithCentre P) ∧
    (D < P.card ↔ OnRound P ∨ WithCentre P) ∧
    (¬ OnRound P → ¬ WithCentre P → ThinCircles P ∧ BoundedPairs P 576 ∧
      P.card * (P.card-1) ≤ 576 * D) ∧
    P.card/2 ≤ D ∧ (D = P.card/2 ↔ Extremal P)

theorem principal_law (hg : General P) (hc : Chief P 2)
    (hn : 2000 ≤ P.card) (hm : 5*(lines P).card ≤ 8*P.card) : DistanceLaw P := by
  obtain ⟨F,hf⟩ := principal_form hg hc hn hm
  have ht := hf.lower
  rw [card_image_of_injective _ F.injective] at ht
  have hh := principal_distance hg hc hn hm
  obtain ⟨hr,hw,hd,hp⟩ := precise hh hn hm (by omega)
  have hl : P.card/2 ≤ (lengths P).card := by
    by_cases hc : (lengths P).card < P.card
    · rcases hd.mp hc with h|h
      · have := hr.mpr h
        omega
      have := hw.mpr h
      omega
    omega
  refine ⟨hr,hw,hd,hp,hl,?_,fun he => (he.upper hn).antisymm hl⟩
  intro he
  have ha : OnRound P := by
    rcases hd.mp (by omega) with h|h
    · exact h
    have := hw.mpr h
    omega
  have hs := hr.mpr ha
  have hu : round F.symm := by
    by_contra hh
    have he := thin_map hh (fun _ => hf.unit)
    rw [image_affine_symm] at he
    exact (thin_excludes (by omega) he).1 ha
  obtain ⟨a,b,ha,hj⟩ := round_in_polygon hu (by omega)
    (hf.small (by rw [card_image_of_injective _ F.injective]; omega))
  rw [image_affine_symm] at hj
  exact extremal_of_polygon ha hj (by omega)

theorem conic_law (hg : General P) (hs : A ⊆ P) (hc : OnConic A)
    (ha : 7*P.card ≤ 8*A.card) (hn : 2000 ≤ P.card)
    (hm : 5*(lines P).card ≤ 8*P.card) : DistanceLaw P :=
  principal_law hg (principal_of_large_conic hg hs hc ha hn hm) hn hm

theorem uniform_law :
    ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ P : Finset ℂ, General P → N ≤ P.card →
      ((lines P).card : ℝ) ≤ (3/2+η)*P.card → DistanceLaw P := by
  obtain ⟨η,hη,N,hc⟩ := jamison_uniform_chief
  refine ⟨min η (1/10),lt_min hη (by norm_num),max N 2000,?_⟩
  intro P hg hn hm
  obtain ⟨hn,hn'⟩ := max_le_iff.mp hn
  have hq : InBand η P.card (lines P).card :=
    hm.trans (mul_le_mul_of_nonneg_right (add_le_add_right (min_le_left ..) _) (by positivity))
  exact principal_law hg (hc P hg hn hq) hn' (narrow (min_le_right ..) hm)

end Chord

end Directions
