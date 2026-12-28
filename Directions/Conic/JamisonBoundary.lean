module

public import Directions.Conic.SpinBalance

/-!
# Boundary obstructions for two adjacent directions
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open scoped Classical
open Wiring Wiring.Local Turn
variable {P : Finset ℂ} {i m W : ℕ} {I : Finset ℕ}

/-- Every two neighbouring columns in a nonempty simple wiring
have at least two unmatched endpoints in total. -/
theorem neighbors_min (hg : General P) (hs : Set.InjOn Complex.re ↑P)
    (hn : 0<P.card) (i : ℕ) : 2≤vacancies P i :=
  vacancies_lower ⟨hg,hs⟩ hn i

theorem jamison_neighbors_wide (he : OnEllipse P) (hs : Set.InjOn Complex.re ↑P)
    (hm : (lines P).card+vacancies P i<2*P.card) (hl : (lines P).card+5≤2*P.card) :
    ∃ F : PlaneMap, P.image F⊆roots (lines P).card :=
  pure_wide ⟨he.general,hs⟩ he hm hl

theorem jamison_neighbors_odd (he : OnEllipse P) (hs : Set.InjOn Complex.re ↑P)
    (hn : Odd P.card) (hm : (lines P).card+vacancies P i+1<2*P.card) :
    ∃ F : PlaneMap, P.image F⊆roots (lines P).card := by
  have hP : Regular P := ⟨he.general,hs⟩
  by_cases hl : (lines P).card+5≤2*P.card
  · exact pure_wide hP he (i:=i) (by omega) hl
  obtain ⟨j,hj⟩ := even_steps hP i
  obtain ⟨k,hk⟩ := even_steps hP (i+1)
  obtain ⟨r,hr⟩ := hn
  unfold vacancies at hm
  exact balanced hP he (i:=i) (by omega) (by omega) (by omega)

/-- At equality a failure of polygon recognition forces central symmetry. -/
theorem jamison_neighbors_boundary (he : OnEllipse P) (hs : Set.InjOn Complex.re ↑P)
    (hm : (lines P).card+vacancies P i+1<2*P.card)
    (hno : ¬∃ F : PlaneMap, P.image F⊆roots (lines P).card) :
    Even P.card ∧ (lines P).card+4=2*P.card ∧ vacancies P i=2 ∧
       ∃ c : ℂ, c∉P ∧ ∀ x∈P, 2*c-x∈P := by
  have hP : Regular P := ⟨he.general,hs⟩
  have hv := vacancies_lower hP (by omega) i
  have hn : Even P.card := Nat.not_odd_iff_even.mp (fun h =>
    hno (jamison_neighbors_odd he hs h hm))
  have hl : ¬(lines P).card+5≤2*P.card :=
    fun h => hno (pure_wide hP he (i:=i) (by omega) h)
  exact ⟨hn,by omega,by omega,(critical hP he (i:=i) (by omega) (by omega)).resolve_left hno⟩

/-- Excluding both numerical boundary cases is enough, with no
smallness condition on the fraction of omitted vertices. -/
theorem jamison_neighbors_cases (he : OnEllipse P) (hs : Set.InjOn Complex.re ↑P)
    (hm : (lines P).card+vacancies P i<2*P.card)
    (hno : ¬∃ F : PlaneMap, P.image F⊆roots (lines P).card) :
    vacancies P i=2 ∧ ((lines P).card+3=2*P.card ∨
      (lines P).card+4=2*P.card ∧ Even P.card ∧
        ∃ c : ℂ, c∉P ∧ ∀ x∈P, 2*c-x∈P) := by
  have hP : Regular P := ⟨he.general,hs⟩
  have hv := vacancies_lower hP (by omega) i
  have hl : ¬(lines P).card+5≤2*P.card := fun h => hno (pure_wide hP he hm h)
  obtain ⟨j,hj⟩ := even_steps hP i
  obtain ⟨k,hk⟩ := even_steps hP (i+1)
  have hh : vacancies P i=2 := by unfold vacancies at *;omega
  refine ⟨hh,?_⟩
  by_cases h : (lines P).card+3=2*P.card
  · exact .inl h
  obtain ⟨hn,he',-,hc⟩ := jamison_neighbors_boundary he hs (i:=i) (by omega) hno
  exact .inr ⟨he',hn,hc⟩

theorem jamison_neighbors_center_wide (hg : General P) (hs : Set.InjOn Complex.re ↑P)
    (he : EllipseOrCentre P) (hm : (lines P).card+vacancies P i+4<2*P.card) :
    ∃ F : PlaneMap, P.image F⊆roots (lines P).card :=
  center_wide ⟨hg,hs⟩ he hm

theorem jamison_neighbors_blocks_wide (hg : General P) (hs : Set.InjOn Complex.re ↑P)
    (hw : 0<W) (hn : 10^10*W^8*2^7≤P.card)
    (hi : 99*P.card≤100*W*I.card) (hq : Blocks P I W)
    (hm : (lines P).card+vacancies P i+4<2*P.card) :
    ∃ F : PlaneMap, P.image F⊆roots (lines P).card := by
  have hv := neighbors_min hg hs (by omega) i
  exact center_wide ⟨hg,hs⟩ (near_ellipse ⟨hg,hs⟩ hw hn (by omega) hi hq) hm

end Directions
