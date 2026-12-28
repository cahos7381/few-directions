module

public import Directions.Rotation.Kinetic27Paste

/-!
# Piecewise paths with accumulated exceptional time
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace Directions.Kinetic

open Slab Trace Filter
open scoped Topology


variable {M : Motion} {A B u v s t a b δ κ : ℝ} {f g f' g' : ℝ → ℝ}

/-- A partialCost estimate suffices, since a second path will be run backwards.
An increase of the charge g witnesses a nearby failed jump. -/
structure Approx (M : Motion) (a b δ κ B s t : ℝ) (f g : ℝ → ℝ) : Prop where
  rank : RankPath M a f
  speed : Timed M 1 g
  mono : Monotone g
  cost : M.gap s (f s) t (f t) ≤ b*(M.clock t-M.clock s) + 2*(g t-g s)
  partialCost : ∀ x ∈ Icc s t, M.gap s (f s) x (f x) ≤
    b*(M.clock x-M.clock s) + 2*(g x-g s) + (a+2)*δ
  witness : ∀ x y : ℝ, s ≤ x → x ≤ y → y ≤ t → g x < g y →
    ∃ z, s ≤ z ∧ x-κ ≤ z ∧ z ≤ y ∧ ¬Available M a b δ κ B z (f z)

theorem Approx.concat (h : Approx M a b δ κ B s t f g) (h' : Approx M a b δ κ B t u f' g')
    (hst : s ≤ t) (htu : t ≤ u) (hf : f t = f' t) (hg : g t = g' t) :
    Approx M a b δ κ B s u (paste t f f') (paste t g g') := by
  refine ⟨h.rank.paste_at h'.rank hf,h.speed.paste_at h'.speed hg,
    monotone_paste h.mono h'.mono hg,?_,?_,?_⟩
  · rw [paste_left _ _ hst,paste_left _ _ hst,paste_right hf htu,paste_right hg htu]
    have he := h.cost
    rw [hf,hg] at he
    linarith only [he,h'.cost,M.triangle s (f s) t (f' t) u (f' u)]
  · intro x hx
    rw [paste_left _ _ hst,paste_left _ _ hst]
    rcases le_total x t with ht|ht
    · rw [paste_left _ _ ht,paste_left _ _ ht]
      exact h.partialCost x ⟨hx.1,ht⟩
    rw [paste_right hf ht,paste_right hg ht]
    have he := h.cost
    rw [hf,hg] at he
    linarith only [he,h'.partialCost x ⟨ht,hx.2⟩,M.triangle s (f s) t (f' t) x (f' x)]
  intro x y hsx hxy hyu he
  have h₁ {w : ℝ} (hxw : x ≤ w) (hwy : w ≤ y) (hwt : w ≤ t) (hw : g x < g w) :
      ∃ z, s ≤ z ∧ x-κ ≤ z ∧ z ≤ y ∧ ¬Available M a b δ κ B z (paste t f f' z) := by
    obtain ⟨z,hz,hz',hzw,hn⟩ := h.witness x w hsx hxw hwt hw
    exact ⟨z,hz,hz',hzw.trans hwy,by rwa [paste_left _ _ (hzw.trans hwt)]⟩
  have h₂ {w : ℝ} (hxw : x ≤ w) (hwy : w ≤ y) (htw : t ≤ w) (hw : g' w < g' y) :
      ∃ z, s ≤ z ∧ x-κ ≤ z ∧ z ≤ y ∧ ¬Available M a b δ κ B z (paste t f f' z) := by
    obtain ⟨z,hz,hz',hzy,hn⟩ := h'.witness w y htw hwy hyu hw
    exact ⟨z,hst.trans hz,(sub_le_sub hxw le_rfl).trans hz',hzy,by rwa [paste_right hf hz]⟩
  rcases le_total y t with hy|hy
  · rw [paste_left _ _ hy,paste_left _ _ (hxy.trans hy)] at he
    exact h₁ hxy le_rfl hy he
  rw [paste_right hg hy] at he
  rcases le_total t x with hx|hx
  · rw [paste_right hg hx] at he
    exact h₂ le_rfl hxy hx he
  rw [paste_left _ _ hx] at he
  rcases lt_or_ge (g x) (g t) with hc|hc
  · exact h₁ hx hy le_rfl hc
  exact h₂ hx hy le_rfl (hg.ge.trans_lt (hc.trans_lt he))

theorem Approx.normalized (h : Approx M a b δ κ B s t f g) :
    Approx M a b δ κ B s t f (fun x => g x-g s) := by
  refine ⟨h.rank,?_,fun x y hxy => sub_le_sub (h.mono hxy) le_rfl,?_,?_,?_⟩
  · intro x y hxy
    simpa only [sub_sub_sub_cancel_right] using h.speed x y hxy
  · simpa only [sub_sub_sub_cancel_right] using h.cost
  · intro x hx
    simpa only [sub_sub_sub_cancel_right] using h.partialCost x hx
  intro x y hx hxy hy he
  apply h.witness x y hx hxy hy
  exact (sub_lt_sub_iff_right _).mp he

end Directions.Kinetic
