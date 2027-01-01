/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Localization.SeatSparse

/-!
# Supplying the two-speed observation test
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

open Rank.Wild.Drawing

section Sequences

variable {P : ℕ → Finset ℂ} {B : ℝ} {R : ℕ → ℕ}
  {E F G : ℕ → Finset (ℂ × ℂ)}

theorem colors (hl : SlowLines P D) (hs : Subpower R (fun n => (P n).card))
    (h₁ : LineSmall P) (h₂ : RatioSmall P)
    (h : ∀ᶠ n in atTop, SelectionAt (P n) (E n) (F n) (G n) K d C (rootBound 3 (P n).card)) :
    Colors P (fun n => lhs (F n)) (fun n => rhs (F n)) E G R K d := by
  refine ⟨h.mono (fun _ hn => hn.block),h.mono (fun _ hn => hn.dense),?_,?_⟩
  · intro A c q ha hc
    filter_upwards [h₁ (coefficient_one D K (2*q) c) (2*q) hs,eventually_gt_atTop 0]
      with k hk hk'
    filter_upwards [hk,h,hs 4] with n hb hn hr
    obtain ⟨g,hg⟩ := hn.geometry
    have hw := (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp (hr.le.trans hg.width)
    exact g.line_cost hg hw ha hc hk' (hl.count n) hb.le
  intro A c q ha hc α hα hα'
  filter_upwards [h₂ (scaled_one D K (2*q) c α) hα hα' (2*q) hs] with b hb
  filter_upwards [hb,h,hs 4] with n hb' hn hr
  obtain ⟨g,hg⟩ := hn.geometry
  have hw := (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp (hr.le.trans hg.width)
  exact g.ratio_cost hg hw ha hc hα (hl.count n) hb'.le

/-- The same selected family supplies every fixed line and ratio test.
No additional subsequence is needed. -/
theorem supply (hb : Rank.Wild.Drawing.Boards P B) (hl : SlowLines P D) (ht : ThinTraces P)
    (h₁ : LineSmall P) (h₂ : RatioSmall P) (hs : Subpower R (fun n => (P n).card)) :
    Supply P R := by
  intro E q he
  obtain ⟨K,d,C,hk,hd,h⟩ := select_uniform hb hl ht q
  let S (n : ℕ) (F G : Finset (ℂ × ℂ)) :=
    SelectionAt (P n) (E n) F G K d C (rootBound 3 (P n).card)
  have hh : ∀ᶠ n in atTop, ∃ F G, S n F G := by
    filter_upwards [he,h] with n he' h'
    exact h' _ he'.1 he'.2
  have ha : ∀ n, (∃ F G, S n F G) → ∃ F G, S n F G := fun _ h' => h'
  choose! F G hg using ha
  have h₀ : ∀ᶠ n in atTop, S n (F n) (G n) := hh.mono (fun n hn => hg n hn)
  exact ⟨id,fun n => lhs (F n),fun n => rhs (F n),G,K,d,strictMono_id,hk,hd,
    colors hl hs h₁ h₂ h₀⟩

end Sequences

end Directions.BandGap.Lift.TwoObserver.Selection
