module

public import Directions.Conic.FormDisjoint

/-!
# Shape classification under the strict two-slope inequality
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open scoped Classical
open Wiring Turn Turn.Shapes
variable {P : Finset ℂ} {i : ℕ}

/-- The two exceptions have no representation in a polygon of order below
twice the number of points minus two, and their direction counts are exact. -/
theorem jamison_shape_counts (hn : 5≤P.card) :
    (Single P → (lines P).card+3=2*P.card ∧
      ∀ m, 0<m → FitsOrder P m → 2*P.card≤m+2) ∧
    (Paired P → (lines P).card+4=2*P.card+P.card%2 ∧
      ∀ m, 0<m → FitsOrder P m → Even m ∧ 2*P.card≤m+2) ∧
    ¬(Single P ∧ Paired P) :=
  ⟨fun h => h.data hn,fun h => h.data hn,fun ⟨h,k⟩ => h.excludes k hn⟩

theorem jamison_shape_obstruction (hn : 5≤P.card) (h : Single P ∨ Paired P) :
    ¬FitsOrder P (lines P).card := by
  intro he
  rcases h with h|h
  · obtain ⟨hm,hf⟩ := h.data hn
    have := hf _ (by omega) he
    omega
  obtain ⟨hm,hf⟩ := h.data hn
  have := (hf _ (by omega) he).2
  omega

/-- For points already satisfying the strict local inequality this completely
classifies the exceptions up to invertible affine maps. The common ratio may
have infinite order. -/
theorem jamison_neighbors_shapes (hn : 5≤P.card)
    (he : OnEllipse P) (hs : Set.InjOn Complex.re ↑P)
    (hm : (lines P).card+vacancies P i<2*P.card) :
    (¬∃ F : PlaneMap, P.image F⊆roots (lines P).card) ↔ Single P ∨ Paired P := by
  refine ⟨fun h => ?_,jamison_shape_obstruction hn⟩
  obtain ⟨F,g,c,o⟩ := from_failure ⟨he.general,hs⟩ he hn hm h
  exact o.either

end Directions
