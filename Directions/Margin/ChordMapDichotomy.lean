module

public import Directions.Margin.ChordMapCircleTest

/-!
# Biconditionals for the two linear distance counts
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

open Turn Turn.Petals Jet RimSpectrum
variable {η : ℝ} {N k : ℕ}

theorem uniform_precise :
    ∃ η : ℝ, 0 < η ∧ ∃ N k : ℕ, 0 < k ∧ ∀ P : Finset ℂ, General P → N ≤ P.card →
      ((lines P).card : ℝ) ≤ (3/2+η)*P.card →
      ((lengths P).card = (lines P).card/2 ↔ OnRound P) ∧
      ((lengths P).card = (lines P).card/2+1 ↔ WithCentre P) ∧
      ((lengths P).card < P.card ↔ OnRound P ∨ WithCentre P) ∧
      (¬OnRound P → ¬WithCentre P → ThinCircles P ∧ BoundedPairs P k ∧
        P.card * (P.card - 1) ≤ k * (lengths P).card) := by
  obtain ⟨η,hη,he,N,hn,hf⟩ := uniform_form
  refine ⟨η,hη,max N (edgeBound+1),edgeBound,by unfold edgeBound; omega,?_⟩
  intro P hg hp hm
  obtain ⟨hp,hw⟩ := max_le_iff.mp hp
  obtain ⟨F,h⟩ := hf P hg hp hm
  exact precise (alternatives_of_form h) (hn.trans hp) (narrow he hm) hw

end Chord

end Directions
