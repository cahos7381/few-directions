module

public import Lift30.Background.Rigidity.CloseEqualCount

/-!
# Uniqueness throughout the gap below twice the missing ratio order
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open scoped Classical Pointwise
open Wiring Turn Turn.Shapes Turn.Petals Phase
variable {P S : Finset ℂ} {n m i j k h r N : ℕ} {g : ℂ} {F : PlaneMap}


open Turn.Rim

/-- Each terminal projected layer costs a full fibre's worth of broken steps. -/
theorem jamison_projected_losses {d : ℕ} {δ : ℂ} (f : Pair S r d δ)
    (hg : g∈roots (2*r*d)) :
    (breaks (shadow S d) (g^d)).card*d ≤ (breaks S g).card :=
  f.multiply hg

theorem jamison_depth_stability {d : ℕ} {δ : ℂ} (f : Pair S r d δ) (hr : 1<r) :
    ((∃ j<2*d, Attained S j) ↔ Consecutive S r d) ∧
    (Consecutive S r d ↔ Attained S (d+1)) ∧
    (Attained S (d+1) ↔ affineClass S=affineClass (crown r d δ)) :=
  ⟨f.small_iff hr,⟨fun h => f.minimum hr (f.class_of_consecutive hr h),
    fun h => f.short hr (by have := f.depth;omega) h⟩,f.min_iff hr⟩

theorem jamison_depth_classes {d : ℕ} (hr : 1<r) (hd : 1<d) (ho : Odd d) :
    Set.BijOn (fun z => affineClass (crown r d z)) ↑(Neck.tops d) (fewClasses r d) ∧
      (fewClasses r d).ncard=d.totient/2 :=
  ⟨few_bij hr hd ho,few_count hr hd ho⟩

/-- The non-centrally symmetric exceptional configurations admitting four
vacancies, with no preliminary assumption that a polygon order exists. -/
theorem jamison_four_noncentral (hn : 5≤P.card) :
    (OnEllipse P ∧ (lines P).card+4=2*P.card ∧ ¬FitsOrder P (lines P).card ∧
      ¬(∃ z : ℂ, ∀ x∈P, 2*z-x∈P) ∧
      ∃ (F : PlaneMap) (i : ℕ), Set.InjOn Complex.re ↑(P.image F) ∧
        vacancies (P.image F) i=4) ↔
    ∃ r, 1<r ∧ P.card=3*r+1 ∧ affineClass P=affineClass (tripleArc r) := by
  rw [←presentation]
  exact triple_iff hn

end Directions
