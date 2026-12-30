/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Ranks.RatioChoice

/-!
# Barycentric coordinates as cross-ratios of four slopes
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Tail

open Directions.LatticeGap
open _root_.Lift30 (secTime ratioField crossRatio crossRatio_mem)

variable {g : Grid ℤ} {v u τ : ℤ → ℝ} {a b c x : ℤ} {J : Type*} {t : J → ℝ}

def coordinate (v u : ℤ → ℝ) (a b c x : ℤ) :=
  det (v a,u a) (v x,u x) (v c,u c) / det (v a,u a) (v b,u b) (v c,u c)

theorem RankInput.ratio (h : RankInput g v u τ) (hab : a ≠ b) (hac : a ≠ c)
    (hd₀ : det (v a,u a) (v b,u b) (v c,u c) ≠ 0)
    (hx : det (v a,u a) (v b,u b) (v x,u x) ≠ 0) :
    coordinate v u a b c x =
      crossRatio (secTime v u a c) (secTime v u b x) (secTime v u a x) (secTime v u a b) := by
  have h₁ := sub_ne_zero.mpr (h.different hd₀).symm
  have h₂ := sub_ne_zero.mpr (h.different_at hx).symm
  have hd := sub_ne_zero.mpr (h.injective.ne hab.symm)
  have hc := sub_ne_zero.mpr (h.injective.ne hac.symm)
  unfold coordinate crossRatio
  rw [det_formula h.injective,det_formula h.injective]
  have he : (v x-v a)*(secTime v u b x - secTime v u a x) =
      (v b-v a)*(secTime v u b x - secTime v u a b) := by
    linear_combination slope_times h.injective u b x - slope_times h.injective u a x +
      slope_times h.injective u a b
  field_simp
  linear_combination (secTime v u a c - secTime v u a x)*he

theorem RankInput.mem_ratio_direct (h : RankInput g v u τ)
    (hs : ∀ i j, i ≠ j → secTime v u i j ∈ Set.range t)
    (hab : a ≠ b) (hac : a ≠ c)
    (hd₀ : det (v a,u a) (v b,u b) (v c,u c) ≠ 0)
    (hx : det (v a,u a) (v b,u b) (v x,u x) ≠ 0) :
    coordinate v u a b c x ∈ ratioField t := by
  have hax : a ≠ x := by rintro rfl; simp [det] at hx
  have hbx : b ≠ x := by rintro rfl; simp [det,mul_comm] at hx
  rw [h.ratio hab hac hd₀ hx]
  obtain ⟨a',ha'⟩ := hs a c hac
  obtain ⟨b',hb'⟩ := hs b x hbx
  obtain ⟨c',hc'⟩ := hs a x hax
  obtain ⟨d',hd'⟩ := hs a b hab
  rw [← ha',← hb',← hc',← hd']
  exact crossRatio_mem ..

theorem RankInput.equal_at (h : RankInput g v u τ) (hab : a ≠ b) (hbx : b ≠ x)
    (hx : det (v a,u a) (v b,u b) (v x,u x) = 0) :
    secTime v u b x = secTime v u b a := by
  rw [← det_cycle,det_formula h.injective] at hx
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left
    (mul_ne_zero (sub_ne_zero.mpr (h.injective.ne hbx.symm))
      (sub_ne_zero.mpr (h.injective.ne hab))))).symm

theorem RankInput.mem_ratio (h : RankInput g v u τ)
    (hs : ∀ i j, i ≠ j → secTime v u i j ∈ Set.range t)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hd : det (v a,u a) (v b,u b) (v c,u c) ≠ 0) (x : ℤ) :
    coordinate v u a b c x ∈ ratioField t := by
  by_cases hbx : b = x
  · subst x
    rw [coordinate,div_self hd]
    exact one_mem _
  by_cases hx : det (v a,u a) (v b,u b) (v x,u x) = 0
  · have hx' : det (v c,u c) (v b,u b) (v x,u x) ≠ 0 := by
      intro he
      have hh := (h.equal_at hab hbx hx).symm.trans (h.equal_at hbc.symm hbx he)
      exact h.different (by rw [det_swap,det_cycle]; exact neg_ne_zero.mpr hd) hh
    have he : coordinate v u a b c x = coordinate v u c b a x := by
      have he (r s z : ℝ × ℝ) : det z s r = -det r s z := by
        simp only [det]; ring
      rw [coordinate,coordinate,he _ _ (v c,u c),he _ _ (v c,u c),neg_div_neg_eq]
    rw [he]
    apply h.mem_ratio_direct hs hbc.symm hac.symm _ hx'
    rw [det_cycle,det_swap]
    exact neg_ne_zero.mpr hd
  exact h.mem_ratio_direct hs hab hac hd hx

end Directions.BandGap.Lift.Tail
