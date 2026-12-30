module

public import Lift30.Background.Rigidity.IsleTriple
public import Lift30.Background.Rigidity.IsleFirst
public import Lift30.Background.Rigidity.IsleEven
public import Lift30.Background.Rigidity.IsleOdd

/-!
# The isolated order twenty-four and the first all-distinct configurations
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open scoped Classical Pointwise
open Wiring Turn Turn.Shapes Turn.Petals Phase
variable {P S : Finset ℂ} {n m i j k h r N : ℕ} {g : ℂ} {F : PlaneMap}

open Turn.Isle

theorem jamison_island_model (hg : IsPrimitiveRoot g 24) :
    P.card=7 ∧ (lines P).card=20 ∧ FitsOrder P 24 ↔
      ∃! p : Finset ℕ × PlaneMap, p.1∈Isle.reps24 ∧ Isle.place g p=P :=
  atlas24.classify hg

theorem jamison_island_count :
    ((samples 24 7 20).image affineClass).card=3 ∧ (samples 24 7 20).card=144 := by
  have h := atlas24.sizes
  rw [show reps24.card=3 by decide] at h
  exact h

theorem jamison_island_rigid (hc : P.card=7) (hm : (lines P).card=20)
    (hf : FitsOrder P 24) (he : P.image F=P) : F=AffineEquiv.refl ℝ ℂ :=
  atlas24.trivial hc hm hf he

theorem jamison_island_triple (hg : IsPrimitiveRoot g 24) (hs : S⊆roots 24)
    (hc : S.card=7) (hl : (lines S).card=20) :
    ∃! x, x∈S ∧ g*x∈S ∧ g⁻¹*x∈S := by
  obtain ⟨x,hx⟩ := card_eq_one.mp (Isle.triple hg hs hc hl)
  have he (y) : (y∈S ∧ g*y∈S ∧ g⁻¹*y∈S) ↔ y=x := by
    have hv : y∈centers g S ↔ y=x := by rw [hx,mem_singleton]
    rwa [centers,mem_filter] at hv
  exact ⟨x,(he x).mpr rfl,fun y hy => (he y).mp hy⟩

theorem jamison_distinct_catalogues :
    (((samples 11 5 10).image affineClass).card=1 ∧ (samples 11 5 10).card=22) ∧
    (((samples 19 6 15).image affineClass).card=3 ∧ (samples 19 6 15).card=114) ∧
    (((samples 28 7 21).image affineClass).card=9 ∧ (samples 28 7 21).card=504) ∧
    (((samples 29 7 21).image affineClass).card=2 ∧ (samples 29 7 21).card=116) := by
  have a := atlas11.sizes
  have b := atlas19.sizes
  have c := atlas28.sizes
  have d := atlas29.sizes
  rw [show reps11.card=1 by decide] at a
  rw [show reps19.card=3 by decide] at b
  rw [show reps28.card=9 by decide +kernel] at c
  rw [show reps29.card=2 by decide] at d
  exact ⟨a,b,c,d⟩

end Directions
