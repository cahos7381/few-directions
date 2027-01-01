/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Localization.SeatLarge

/-!
# Minor side size and a common cover for both orientations
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.TwoObserver.Selection

open Wiring Rank.Projection


variable {P X Y U V : Finset ℂ} {E F G Z U₀ V₀ : Finset (ℂ × ℂ)} {e f g : ℂ × ℂ}
  {K D C S N A d J B W I b c k L T H R M i j t q l m a s : ℕ} {r : ℤ} {x y u v p w : ℂ}

open Angles Shelves
variable {α β : Type*} {z : ℂ} {r₀ w₀ : ℝ} {p₀ : ℂ → ℝ}

namespace Geometry

variable (h : Geometry P F K) {a₁ b₁ a₂ b₂ : ℤ} {c₁ c₂ : ℤ × ℤ}

structure Fit (h : Geometry P F K) (C : ℕ) (c : ℤ × ℤ) : Prop where
  regular : h.Regular C c
  large : h.Large c.1

def Inside (W : ℕ) (e : ℂ × ℂ) := Bracket P (h.product (h.key e)) W e

theorem clearance (hc : 0 < C) (hf : h.Fit C c₁)
    (hq : (C*(q*fringe K W))^2 ≤ P.card) : q*fringe K W ≤ h.minor c₁ := by
  apply Nat.le_of_mul_le_mul_left _ hc
  apply le_trans _ (show h.major c₁ ≤ C*h.minor c₁ from hf.regular.size)
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  exact (hq.trans hf.large).trans (Nat.pow_le_pow_left (le_max_left ..) _)

theorem clear_cost (hs : E ⊆ F) (hc : 0 < C) (hf : ∀ e ∈ E, h.Fit C (h.key e))
    (hq : (C*(q*fringe K W))^2 ≤ P.card) : Saves P q E (h.Inside W) := by
  apply h.collect_area ((filter_subset _ _).trans hs)
  intro c _ G hg hg' hn
  have he : G ⊆ E := hg.trans (filter_subset _ _)
  have hp := h.at_most (he.trans hs) hg'
  obtain ⟨e,he'⟩ := hn
  have hh : h.Fit C c := by rw [←hg' _ he'];exact hf _ (he he')
  have hu : q*fringe K W ≤ (h.ys c.2).card := (h.clearance hc hh hq).trans (min_le_right ..)
  have hb (e) (he : e ∈ G) : ¬Bracket P (h.product c) W e := by
    rw [←hg' e he]
    exact (mem_filter.mp (hg he)).2
  have hy := fringe_cost h.clean (fun _ h' => h.narrow.short _ (hs (he h')))
    (fun _ h' => (mem_product.mp (hp h')).1) hp hb
  apply (Nat.mul_le_mul_left _ hy).trans
  rw [product,card_product,←mul_assoc,mul_comm]
  exact Nat.mul_le_mul_left _ hu

theorem shared (he : e ∈ F) (hf : f ∈ F) (hv : h.Inside W e)
    (ht : Close W (time P e) (time P f)) (hh : e.1=f.1 ∨ e.2=f.2) : h.key e=h.key f := by
  obtain ⟨ha,hb⟩ := mem_product.mp (h.keys he)
  obtain ⟨ha',hb'⟩ := mem_product.mp (h.keys hf)
  have h₁ := h.in_interval hv ht
  have h₂ := h.owns_time (h.owned hf)
  unfold key at *
  rcases hh with h'|h'
  · rw [h'] at h₁ ⊢
    exact Prod.ext rfl (h.share_left hb hb' h₁ h₂)
  rw [h'] at h₁ ⊢
  exact Prod.ext (h.share_right ha ha' h₁ h₂) rfl

structure Refit (h : Geometry P F K) (C W : ℕ) (G : Finset (ℂ × ℂ)) : Prop where
  sub : G ⊆ F
  fit : ∀ e ∈ G, h.Fit C (h.key e)
  interior : ∀ e ∈ G, h.Inside W e
  width : P.card ≤ W^4

theorem refit (hd : Dense P d F) (hr : Ready P D K (4*(2*(2*d))) L R)
    (hw : P.card ≤ W^4)
    (hq : (ratio D K (4*d)*(4*(2*(2*(2*d)))*fringe K W))^2 ≤ P.card) :
    ∃ G, Dense P (2*(2*(2*(2*d)))) G ∧ h.Refit (ratio D K (4*d)) W G := by
  obtain ⟨U,hu,hd',hu'⟩ := h.regular hd hr.ambient
  obtain ⟨V,hv,hd'',hv'⟩ := h.large_bins hd' hu hr
  have hf (e) (he : e ∈ V) : h.Fit (ratio D K (4*d)) (h.key e) :=
    ⟨hu' _ (hv he),hv' _ he⟩
  obtain ⟨G,hg,hd₀,hg'⟩ := dense_trim hd'' _ (h.clear_cost (hv.trans hu) (Nat.succ_pos _) hf hq)
  exact ⟨G,hd₀,hg.trans (hv.trans hu),fun _ h' => hf _ (hg h'),hg',hw⟩

end Geometry

end Directions.BandGap.Lift.TwoObserver.Selection
