module

public import Directions.Reduction.BandGapAtomLocal

/-!
# Color only non-atomic targets and give all other samples distinct colors
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter
open scoped Topology

open Wiring Wiring.Sectors

/-- Away from the desired target neighborhood give every sample its own color. -/
def selective (P : Finset ℂ) (S : Set ℂ) (R : ℝ) (z : ℂ) : Cell :=
  if byTarget S R z then (2 * (tile (R/2) z).1, (tile (R/2) z).2)
  else (2 * place P 0 z + 1, 0)

variable {P : Finset ℂ} {x y : ℂ} {S : Set ℂ} {R ε : ℝ} {Q L : ℕ}

theorem selected_target (hx : byTarget S R x)
    (he : selective P S R x = selective P S R y) :
    byTarget S R y ∧ tile (R/2) x = tile (R/2) y := by
  rw [selective, ite_eq_left hx, selective] at he
  split at he
  · next hy =>
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
    exact ⟨hy,Prod.ext (by omega) h₂⟩
  obtain ⟨h₁,_⟩ := Prod.mk.inj he
  omega

theorem selected_outside (hp : Regular P) (hx : x ∈ P) (hy : y ∈ P)
    (hn : ¬ byTarget S R x) (he : selective P S R x = selective P S R y) : x = y := by
  have hn' : ¬ byTarget S R y := fun h => hn (selected_target h he.symm).1
  rw [selective, ite_eq_right hn, selective, ite_eq_right hn'] at he
  obtain ⟨h₁,_⟩ := Prod.mk.inj he
  exact hp.place_inj 0 hx hy (by omega)

theorem selective_size {D : Finset ℂ} (hp : Regular P)
    (hc : LocalCoarse P S R ε) (hr : 0 < R) (hh : 1 ≤ ε * P.card)
    (hd : D ⊆ P) (hD : ∀ x ∈ D, ∀ y ∈ D, selective P S R x = selective P S R y) :
    (D.card : ℝ) ≤ ε * P.card := by
  rcases D.eq_empty_or_nonempty with h|⟨x,hx⟩
  · rw [h,card_empty,Nat.cast_zero]
    exact zero_le_one.trans hh
  by_cases ht : byTarget S R x
  · let Y := P.filter fun z => R ≤ ‖z-x‖
    have hY : Y ⊆ P := filter_subset _ _
    have hj : Disjoint D Y := by
      refine disjoint_left.mpr fun y hy hy' => ?_
      have hu := selected_target ht (hD x hx y hy)
      have hh' := tile_diameter (by positivity : 0 < R/2) hu.2.symm
      linarith [(mem_filter.mp hy').2]
    have hk : D.card + Y.card ≤ P.card :=
      (card_union_of_disjoint hj).symm.trans_le (card_le_card (union_subset hd hY))
    have hk' : (D.card:ℝ) + Y.card ≤ P.card := by exact_mod_cast hk
    have hs : (1-ε) * P.card ≤ Y.card := hc x (hd hx) ht
    linarith
  have hsub : D ⊆ {x} := fun y hy => mem_singleton.mpr
    (selected_outside hp (hd hx) (hd hy) ht (hD _ hx _ hy)).symm
  have h₁ := card_le_card hsub
  rw [card_singleton] at h₁
  exact le_trans (by exact_mod_cast h₁) hh

end BandGap

end Directions
