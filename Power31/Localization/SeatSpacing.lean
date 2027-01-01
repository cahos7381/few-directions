/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Localization.SeatTrain

/-!
# One-sided spacing with a restricted set of target points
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

namespace Geometry

variable (h : Geometry P F K)

theorem bin_density (hh : h.Refit C W G) (hs : E ⊆ G) (hq : 0 < q) (hm : 0 < M)
    (he : (x,y) ∈ E) (hy : h.yi y=β₀) (ht : label P (x,y)=t) (hw : 0 < ω t)
    (hd : Limited P W (limitRatio 16 q*M) ω (x,y)) (hn : (x,y) ∉ blind P q E) :
    ∃ b : ℝ, ω t*base β₀ ≤ b ∧ ((q*M:ℕ):ℝ)*b ≤
      (aisle (h.ys β₀) (Angles.row P t) (Angles.row P t x) b).card*(ω t*base β₀) := by
  obtain ⟨u,hu,hxu,hle,h₁,h₂,hl⟩ := hd
  have he' := hh.sub (hs he)
  have hx := (mem_offDiag.mp (h.narrow.short _ he').1).1
  have hr := base_pos β₀
  let H := length P (x,u) y
  let σ := |tilt P t-tilt P (tick P x u)|
  rw [ht] at h₁
  obtain ⟨h₃,h₄⟩ := OneSide.spacing_algebra (show (1:ℝ) ≤ 16 by norm_num) hq hm
    (hr.trans_le (h.placed he' hy).1) hle (show 0 ≤ σ from abs_nonneg _)
    (Nat.cast_nonneg H) h₁ h₂
  let b := ω t*base β₀*H/((q:ℝ)^2*M)
  have h₅ : ω t*base β₀ ≤ b := by
    apply (le_div_iff₀ (by positivity)).mpr
    exact mul_le_mul_of_nonneg_left h₃ (by positivity)
  have h₆ : σ*(Angles.spread 16*base β₀) ≤ b := by
    rw [←mul_assoc]
    exact (mul_le_mul_of_nonneg_right h₄ hr.le).trans_eq (by unfold b;ring)
  let Z := aisle (h.ys β₀) (Angles.row P t) (Angles.row P t x) b
  have h₇ : H ≤ q*Z.card := by
    apply (train_count he hn hx hu hxu).trans
    apply Nat.mul_le_mul_left
    apply le_trans (h.train_size hh hs he hy hl hu hxu ht)
    apply card_le_card
    intro a ha
    exact mem_filter.mpr ⟨(mem_filter.mp ha).1,(mem_filter.mp ha).2.trans h₆⟩
  have h₈ : (H:ℝ) ≤ q*(Z.card:ℝ) := by exact_mod_cast h₇
  refine ⟨b,h₅,?_⟩
  apply le_of_mul_le_mul_left _ (show 0 < (q:ℝ) by positivity)
  calc
    _ = ω t*base β₀*H := by rw [Nat.cast_mul];unfold b;field_simp
    _ ≤ ω t*base β₀*(q*(Z.card:ℝ)) := mul_le_mul_of_nonneg_left h₈ (by positivity)
    _ = _ := by unfold Z;ring

theorem bin_column (hh : h.Refit C W G) (hs : E ⊆ G) (hq : 0 < q) (hm : 0 < M)
    (hε : |ε| = 1) (hg : ∀ e ∈ E, OneSide.Gap P ω M ε e)
    (hd : ∀ e ∈ E, Limited P W (limitRatio 16 q*M) ω e)
    (hu : U₀ ⊆ E \ blind P q E)
    (ht : ∀ e ∈ U₀, label P e=t) (hy : ∀ e ∈ U₀, h.yi e.2=β₀) :
    q*U₀.card ≤ 5*K*(h.ys β₀).card := by
  rcases U₀.eq_empty_or_nonempty with h₀|⟨e,he⟩
  · rw [h₀,card_empty,mul_zero];exact Nat.zero_le _
  have hs' := hu.trans sdiff_subset
  have hf := (hs'.trans hs).trans hh.sub
  have hw : 0 < ω t := (ht _ he) ▸ (hg _ (hs' he)).1
  have hr := base_pos β₀
  have ha : q*M*U₀.card ≤ 5*(K*M)*(h.ys β₀).card := by
    apply maximal (f:=fun e => Angles.row P t e.1) (g:=Angles.row P t) (mul_pos hw hr)
    · exact fun _ h' => OneSide.row_bound h.clean hε
        (fun _ h' => h.narrow.short _ (hf h')) ht (fun _ h' => hg _ (hs' h')) hr
        (fun _ h' => h.placed (hf h') (hy _ h')) h'
    rintro ⟨x,y⟩ h'
    exact h.bin_density hh hs hq hm (hs' h') (hy _ h') (ht _ h') hw
      (hd _ (hs' h')) (mem_sdiff.mp (hu h')).2
  apply Nat.le_of_mul_le_mul_right _ hm
  calc
    _ = q*M*U₀.card := by ring
    _ ≤ _ := ha
    _ = _ := by ring

end Geometry

end Directions.BandGap.Lift.TwoObserver.Selection
