/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Localization.SeatLocalization

/-!
# A train of observations stays in one horizontal length bin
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

variable {β₀ : ℤ} {ε Λ : ℝ} {ω : ℕ → ℝ}

def Limited (P : Finset ℂ) (W : ℕ) (Λ : ℝ) (ω : ℕ → ℝ) (e : ℂ × ℂ) :=
  ∃ u ∈ P, e.1 ≠ u ∧ Angles.reach e.1 u ≤ Angles.reach e.1 e.2 ∧
    |tilt P (label P e) - tilt P (tick P e.1 u)| * Angles.reach e.1 u ≤
      16 * ω (label P e) * Angles.reach e.1 e.2 ∧
    Λ * Angles.reach e.1 e.2 ≤ (length P (e.1,u) e.2:ℝ) * Angles.reach e.1 u ∧
    length P (e.1,u) e.2 ≤ W

theorem spread_four : 4 ≤ Angles.spread 16 := by unfold Angles.spread;norm_num

theorem close_train (ha : e ∈ train P E x y u) (hl : length P (x,u) y ≤ W) :
    Close W (time P (x,y)) (time P e) := by
  have hh := mem_Icc.mp (mem_filter.mp ha).2
  unfold length at hl
  dsimp only at hl
  unfold label at hh
  unfold Close time
  dsimp only
  omega

namespace Geometry

variable (h : Geometry P F K)

theorem placed (he : e ∈ F) (hy : h.yi e.2 = β₀) :
    base β₀ ≤ Angles.reach e.1 e.2 ∧ Angles.reach e.1 e.2 ≤ Angles.spread 16*base β₀ := by
  obtain ⟨hx,hv⟩ := mem_product.mp (endpoints _ he)
  have h₀ : e.2 ∈ h.ys β₀ := mem_filter.mpr ⟨hv,hy⟩
  obtain ⟨h₁,h₂⟩ := h.spacing hx h₀
  exact ⟨h₁,h₂.trans (mul_le_mul_of_nonneg_right spread_four (base_pos _).le)⟩

theorem train_bin (hh : h.Refit C W G) (hs : E ⊆ G)
    (he : (x,y) ∈ E) (hy : h.yi y=β₀) (hl : length P (x,u) y ≤ W)
    (ha : e ∈ train P E x y u) :
    e ∈ F ∧ e.2 ∈ h.ys β₀ := by
  obtain ⟨hf,hx⟩ := mem_filter.mp (mem_filter.mp ha).1
  have hf' := hh.sub (hs hf)
  have hk := h.shared (hh.sub (hs he)) hf' (hh.interior _ (hs he))
    (close_train ha hl) (Or.inl hx.symm)
  exact ⟨hf',mem_filter.mpr ⟨mem_image_of_mem _ hf',((Prod.mk.inj hk).2).symm.trans hy⟩⟩

theorem train_size (hh : h.Refit C W G) (hs : E ⊆ G)
    (he : (x,y) ∈ E) (hy : h.yi y=β₀) (hl : length P (x,u) y ≤ W)
    (hu : u ∈ P) (hxu : x ≠ u) (ht : tick P x y=t) :
    (train P E x y u).card ≤ (aisle (h.ys β₀) (Angles.row P t) (Angles.row P t x)
      (|tilt P t-tilt P (tick P x u)| *(Angles.spread 16*base β₀))).card := by
  subst t
  obtain ⟨hx,hy',hxy⟩ := mem_offDiag.mp (h.narrow.short _ (hh.sub (hs he))).1
  apply card_le_card_of_injOn Prod.snd
  · rintro ⟨p,z⟩ ha
    obtain ⟨ha',hz⟩ := h.train_bin hh hs he hy hl ha
    obtain ⟨hf,hj⟩ := mem_filter.mp ha
    have hp := (mem_filter.mp hf).2
    change p = x at hp
    subst p
    obtain ⟨_,hz',hxz⟩ := mem_offDiag.mp (h.narrow.short _ ha').1
    have h₁ : Wiring.Edge P (tick P x z) x z := ⟨hx,hz',hxz,rfl⟩
    have h₂ : Wiring.Edge P (tick P x u) x u := ⟨hx,hu,hxu,rfl⟩
    have h₃ : Wiring.Edge P (tick P x y) x y := ⟨hx,hy',hxy,rfl⟩
    refine mem_filter.mpr ⟨hz,?_⟩
    rw [row_sub,abs_level_eq (h.clean.re_ne hx hz' hxz),←h₁.tilt_eq,
      abs_sub_comm (tilt P (tick P x y)) (tilt P (tick P x u))]
    exact mul_le_mul (corridor_slope h₃.bound h₂.bound hj)
      (h.placed ha' (mem_filter.mp hz).2).2 (abs_nonneg _) (abs_nonneg _)
  intro a ha b hb heq
  exact Prod.ext ((mem_filter.mp (mem_filter.mp ha).1).2.trans
    (mem_filter.mp (mem_filter.mp hb).1).2.symm) heq

end Geometry

end Directions.BandGap.Lift.TwoObserver.Selection
