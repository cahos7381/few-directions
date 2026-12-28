module

public import Directions.Conic.GateShortlist

/-!
# An intrinsic test for two neighbouring directions on an ellipse
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open scoped Classical
open Wiring Turn Turn.Shapes Phase
variable {P A : Finset ℂ} {n k i : ℕ} {g : ℂ}

/-- For a normalized point set and any two-slope vacancy count smaller
than its size, an exact test using only products of distinct points. -/
theorem jamison_pair_test (hu : UnitSet A) (hk : k<A.card) :
    (∃ (P : Finset ℂ) (F : PlaneMap) (i : ℕ), P.image F=A ∧
      Set.InjOn Complex.re ↑P ∧ vacancies P i=k) ↔
    ∃ s∈products A, ∃ t∈products A, s≠t ∧ Facing (products A) s t ∧
      tally A s+tally A t+k=2*A.card :=
  attainable_iff hu hk

/-- The first two slopes suffice for every attainable vacancy count in this range. -/
theorem jamison_pair_first (hu : UnitSet A) (hk : k<A.card) :
    Attained A k ↔ ∃ F : PlaneMap, Set.InjOn Complex.re ↑(A.image F) ∧
      vacancies (A.image F) 0=k := by
  refine ⟨fun h => (h.extract hu hk).realize hu,?_⟩
  rintro ⟨F,hs,hv⟩
  exact ⟨_,F.symm,0,image_affine_symm ..,hs,hv⟩

/-- Single runs. The candidate pairs only involve five central exponents. -/
theorem jamison_single_test (hn : 5≤n) (hg : ‖g‖=1) (hd : Distinct g (2*n-2)) :
    (∃ F : PlaneMap, Set.InjOn Complex.re ↑((arc g n).image F) ∧
      vacancies ((arc g n).image F) 0=2) ↔
    ∃ s t, Near (products (arc g n)) s t ∧ SinglePair n g s t :=
  (jamison_pair_first (single_unit hg) (by rw [hd.card (unit_ne hg) (by omega)];omega)).symm.trans
    (single_test hn hg hd)

/-- Double runs. Opposite labels are excluded even when the raw counts fit. -/
theorem jamison_double_test (hn : 5≤n) (hg : ‖g‖=1) (hd : Distinct (g^2) (n-1)) :
    (∃ F : PlaneMap, Set.InjOn Complex.re ↑((doubleArc g n).image F) ∧
      vacancies ((doubleArc g n).image F) 0=2) ↔
    ∃ s t, Near (products (doubleArc g n)) s t ∧ DoublePair n g s t :=
  (jamison_pair_first (show UnitSet (doubleArc g n) from paired_unit hg)
    (by rw [double_size hn hg hd];omega)).symm.trans (double_test hn hg hd)

end Directions
