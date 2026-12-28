module

public import Directions.Conic.SpinCatalogue

/-!
# Two neighbouring slopes and the minimum enclosing polygon order
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open scoped Classical
open Wiring Turn
variable {P : Finset ℂ} {n m h j i : ℕ}

/-- From five points on, all admissible orders are the multiples of the smallest.
No assumption on the number of directions or the distribution of holes. -/
theorem polygon_orders (hn : 5≤P.card) (hh : 0<h)
    (he : ∃ F : PlaneMap, P.image F⊆roots h) :
    ∃ k, 0<k ∧ ∀ l, 0<l → ((∃ F : PlaneMap, P.image F⊆roots l) ↔ k∣l) :=
  FitsOrder.least he hh hn

/-- Both exceptional counts really do occur. -/
theorem jamison_neighbors_sharp (hn : 5≤n) :
    Obstruction n (2*n-3) ∧ (Obstruction n (2*n-4) ↔ Even n) := by
  refine ⟨gap_three hn,fun he => ?_,gap_four hn⟩
  obtain ⟨P,hp,hq,hs,hm,hu,hf⟩ := he
  have he := jamison_neighbors_boundary hq hs (i:=0) (by omega) (by rwa [hm])
  exact hp ▸ he.1

/-- The two alternatives for failure are sufficient as well as necessary
when only the numerical parameters are specified. -/
theorem jamison_neighbors_failure_iff (hn : 5≤n) (hm : m+j<2*n) :
    (∃ (P : Finset ℂ) (i : ℕ), P.card=n ∧ OnEllipse P ∧ Set.InjOn Complex.re ↑P ∧
      (lines P).card=m ∧ vacancies P i=j ∧ ¬∃ F : PlaneMap, P.image F⊆roots m) ↔
    j=2 ∧ (m+3=2*n ∨ m+4=2*n ∧ Even n) := by
  constructor
  · rintro ⟨P,i,rfl,he,hs,rfl,rfl,hf⟩
    obtain ⟨hu,h|⟨h,hp,-⟩⟩ := jamison_neighbors_cases he hs hm hf
    · exact ⟨hu,.inl h⟩
    exact ⟨hu,.inr ⟨h,hp⟩⟩
  rintro ⟨rfl,h⟩
  have ho : Obstruction n m := by
    rcases h with h|⟨h,hp⟩
    · rw [show m=2*n-3 by omega]
      exact gap_three hn
    rw [show m=2*n-4 by omega]
    exact gap_four hn hp
  obtain ⟨P,hp,hq,hs,hl,hu,hf⟩ := ho
  exact ⟨P,0,hp,hq,hs,hl,hu,hf⟩

theorem jamison_neighbors_orders (hn : 5≤n) (hm : m+3≤2*n) :
    (∃ (P : Finset ℂ) (i : ℕ), P.card=n ∧ Set.InjOn Complex.re ↑P ∧
      (lines P).card=m ∧ m+vacancies P i<2*n ∧ ExactOrder P h) ↔
      n≤m ∧ (h=m ∨ 2*n≤h+2 ∧ (m+3=2*n ∨ m+4=2*n ∧ Even n ∧ Even h)) := by
  constructor
  · rintro ⟨P,i,rfl,hs,rfl,hu,he⟩
    obtain ⟨hc,-,hl⟩ := category_of_small hs hn he hu
    exact ⟨hc,hl⟩
  rintro ⟨hc,hl⟩
  obtain ⟨P,hp,-,hs,hd,hu,he⟩ := small_realized hn (show Category n m h from ⟨hc,hm,hl⟩)
  exact ⟨P,0,hp,hs,hd,by omega,he⟩

/-- Full four-parameter spectrum. h is the least admissible affine polygon
order. The witnessing pair can always be the first two slopes. -/
theorem jamison_neighbors_spectrum (hn : 5≤n) (hm : m+j<2*n) :
    (∃ (P : Finset ℂ) (i : ℕ), P.card=n ∧ Set.InjOn Complex.re ↑P ∧
      (lines P).card=m ∧ vacancies P i=j ∧ 0<h ∧
      (∃ F : PlaneMap, P.image F⊆roots h) ∧
      ∀ l, 0<l → (∃ F : PlaneMap, P.image F⊆roots l) → h≤l) ↔
    n≤m ∧ Even j ∧ 2≤j ∧
      ((h=m ∧ j+2*n≤2*m+2) ∨
      (j=2 ∧ 2*n≤h+2 ∧ (m+3=2*n ∨ (m+4=2*n ∧ Even n ∧ Even h)))) := by
  constructor
  · rintro ⟨P,i,rfl,hs,rfl,rfl,hf⟩
    exact needed hn hs ((exact_iff hn).mpr hf) hm
  intro ha
  obtain ⟨P,hp,-,hs,hd,hu,he⟩ := sufficient hn hm (h:=h) ha
  exact ⟨P,0,hp,hs,hd,hu,(exact_iff (by omega)).mp he⟩

theorem jamison_neighbors_first (hn : 5≤n) (hm : m+j<2*n) :
    Realized n m j h ↔ Allowed n m j h := by
  refine ⟨?_,sufficient hn hm⟩
  rintro ⟨P,rfl,-,hs,rfl,rfl,he⟩
  exact needed hn hs he hm

end Directions
