module

public import Directions.Reduction.BandGapTangentTiles

/-!
# A coarse anti-concentration scale bounds all tile sizes
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open Wiring Wiring.Sectors

variable {P : Finset ℂ} {E : Finset (ℂ × ℂ)} {L Q : ℕ} {T : Finset ℝ}
variable {e f : ℂ × ℂ}

variable {R ε r : ℝ}

theorem coarse_diameter {D : Finset ℂ}
    (h : Coarse P R ε) (hd : D ⊆ P)
    (hs : ∀ p ∈ D, ∀ z ∈ D, ‖p-z‖ < R) (he : 0 ≤ ε) :
    (D.card : ℝ) ≤ ε * P.card := by
  rcases D.eq_empty_or_nonempty with hD|⟨x,hx⟩
  · rw [hD, card_empty, Nat.cast_zero]
    positivity
  let Y := P.filter fun y => R ≤ ‖y-x‖
  have hY : Y ⊆ P := filter_subset _ _
  have hh : Disjoint D Y := by
    refine disjoint_left.mpr fun y hy hy' => ?_
    exact (hs y hy x hx).not_ge (mem_filter.mp hy').2
  have hj : D.card + Y.card ≤ P.card :=
    (card_union_of_disjoint hh).symm.trans_le (card_le_card (union_subset hd hY))
  have hj' : (D.card:ℝ) + Y.card ≤ P.card := by exact_mod_cast hj
  have hy : (1-ε) * P.card ≤ Y.card := h x (hd hx)
  linarith

theorem small_of_diameter {α : Type} {c : ℂ → α}
    (h : Coarse P R ε) (hs : ∀ p z, c p = c z → ‖p-z‖ < R)
    (he : 0 ≤ ε) (hk : 2*(Q:ℝ)*L*ε ≤ 1) : SmallCells P Q L c := by
  intro u
  let D := P.filter fun x => c x = u
  have hd (p) (hp : p ∈ D) (z) (hz : z ∈ D) : ‖p-z‖ < R :=
    hs p z ((mem_filter.mp hp).2.trans (mem_filter.mp hz).2.symm)
  have hh : (D.card : ℝ) ≤ ε * P.card := coarse_diameter h (filter_subset _ _) hd he
  have hy : 2*(Q:ℝ)*D.card*L ≤ P.card := by
    have h₁ := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2*(Q:ℝ)*L)
    have h₂ := mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg P.card)
    linarith
  exact_mod_cast hy

theorem small_tiles (h : Coarse P R ε) (hr : 0 < r) (hd : 2*r ≤ R)
    (he : 0 ≤ ε) (hk : 2*(Q:ℝ)*L*ε ≤ 1) : SmallCells P Q L (tile r) :=
  small_of_diameter h (fun _ _ hx => (tile_diameter hr hx).trans_le hd) he hk

end BandGap

end Directions
