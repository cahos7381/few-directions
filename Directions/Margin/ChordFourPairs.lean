module

public import Directions.Margin.ChordFourUnordered

/-!
# Individual frequencies as cardinalities of sets of unordered pairs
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


theorem two_coset_pairs (hF : ¬round F) (hr : 0 < r) (hh : 0 < h) (hg : ‖g‖ = 1)
    (hs : P ⊆ layers g h 2) : (unordered (P.image F) r).card ≤ min (Universal.bothBound h / 2) 132 := by
  have hc := four_edges hF hh hg hs r hr
  have hu := Universal.two_layer_bound hF hh hg hs r hr
  rw [count_twice] at hc hu
  omega

theorem polygon_pairs (hF : ¬round F) (hr : 0 < r) (hh : 0 < h) (hs : P ⊆ roots h) :
    (unordered (P.image F) r).card ≤ if Odd h then 6 else if 4 ∣ h then 36 else 28 := by
  have hu := Universal.roots_along_bound hF hh hs r hr
  rw [count_twice,Universal.alongBound] at hu
  split_ifs at * <;> omega

theorem strict_pairs :
    ∃ N : ℕ, ∀ P : Finset ℂ, General P → N ≤ P.card →
      2*(lines P).card+3 < 3*P.card → ¬OnRound P →
      ∀ r : ℝ, 0 < r → (unordered P r).card ≤
        if Odd (lines P).card then 6 else if 4 ∣ (lines P).card then 36 else 28 := by
  obtain ⟨N,h⟩ := jamison_strict_universal
  refine ⟨N,?_⟩
  intro P hg hn hm ho r hr
  have hu := (h P hg hn hm ho).1 r hr
  rw [count_twice,Universal.alongBound] at hu
  split_ifs at * <;> omega

theorem uniform_pairs :
    ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ P : Finset ℂ, General P → N ≤ P.card →
      ((lines P).card : ℝ) ≤ (3/2+η)*P.card → ¬OnRound P → ¬WithCentre P →
      (∀ r : ℝ, 0 < r → (unordered P r).card ≤ 132) ∧
      P.card * (P.card-1) ≤ 264 * (lengths P).card := by
  obtain ⟨η,hη,N,h⟩ := uniform_capped
  refine ⟨η,hη,N,?_⟩
  intro P hg hn hm ho hw
  have hu := ((h P hg hn hm).2.2.2.1 ho hw).2.1
  have hc := hu.increase (quota_bounds ..).2
  refine ⟨?_,quadratic_count hc⟩
  intro r hr
  have hb := hc r hr
  rw [count_twice] at hb
  omega

end Chord.Four

end Directions
