/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Ranks.TailFields
public import Lift30.Ranks.RatioField

/-!
# Any two different particles form a triangle with almost every third particle
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Tail

open Directions.LatticeGap
open _root_.Lift30 (secTime ratioField crossRatio crossRatio_mem)

variable {g : Grid ℤ} {v u τ : ℤ → ℝ} {a b c x : ℤ} {J : Type*} {t : J → ℝ}

theorem slope_times (hi : Function.Injective v) (u : ℤ → ℝ) (a b : ℤ) :
    secTime v u a b * (v b - v a) = u b - u a := by
  by_cases h : a = b
  · subst a; simp
  unfold secTime
  rw [← neg_sub (v a) (v b),mul_neg,div_mul_cancel₀ _ (sub_ne_zero.mpr (hi.ne h)),neg_sub]

theorem det_formula (hi : Function.Injective v) (u : ℤ → ℝ) (a b c : ℤ) :
    det (v a,u a) (v b,u b) (v c,u c) =
      (v b-v a)*(v c-v a)*(secTime v u a c-secTime v u a b) := by
  simp only [det]
  linear_combination (v c-v a)*(slope_times hi u a b) - (v b-v a)*(slope_times hi u a c)

theorem sec_reverse (v u : ℤ → ℝ) (a b : ℤ) : secTime v u a b = secTime v u b a := by
  unfold secTime
  rw [← neg_sub (u b) (u a),← neg_sub (v b) (v a),neg_div_neg_eq]

theorem det_cycle (X Y Z : ℝ × ℝ) : det Y Z X = det X Y Z := by
  simp only [det]
  ring

theorem det_swap (X Y Z : ℝ × ℝ) : det X Z Y = -det X Y Z := by
  simp only [det]
  ring

theorem RankInput.different (h : RankInput g v u τ)
    (hd : det (v a,u a) (v b,u b) (v c,u c) ≠ 0) :
    secTime v u a b ≠ secTime v u a c := by
  intro he
  apply hd
  rw [det_formula h.injective,he,sub_self,mul_zero]

theorem RankInput.different_at (h : RankInput g v u τ)
    (hd : det (v a,u a) (v b,u b) (v c,u c) ≠ 0) :
    secTime v u a c ≠ secTime v u b c := by
  rw [sec_reverse v u a c,sec_reverse v u b c]
  apply h.different
  rw [← det_cycle]
  exact hd

theorem RankInput.calendar_finite (h : RankInput g v u τ) (r : ℝ) :
    {j | τ j = r}.Finite := by
  obtain ⟨d,hd⟩ := h.calendar
  obtain ⟨N,hN⟩ := exists_nat_gt (2*|r|+d)
  apply (Set.finite_Icc (-(N:ℤ)) N).subset
  intro j hj
  have he : τ j = r := hj
  have hb := hd j
  rw [he] at hb
  have hh : |j| ≤ (N:ℤ) := by exact_mod_cast hb.trans hN.le
  exact abs_le.mp hh

theorem RankInput.opponents (h : RankInput g v u τ) (r : ℝ) (a : ℤ) :
    {i | a ≠ i ∧ τ (g.hit a i) = r}.Finite := by
  apply Set.Finite.of_finite_image (f:=g.hit a)
  · apply (h.calendar_finite r).subset
    rintro _ ⟨_,hi,rfl⟩
    exact hi.2
  exact fun _ hi _ hj hh => g.matching hi.1 hj.1 hh

theorem RankInput.sec (h : RankInput g v u τ) (hab : a ≠ b) :
    secTime v u a b = τ (g.hit a b) := by
  apply (div_eq_iff (sub_ne_zero.mpr (h.injective.ne hab))).mpr
  linear_combination -h.crossing _ _ hab

theorem RankInput.third (h : RankInput g v u τ) (hab : a ≠ b) :
    ∀ᶠ c in cofinite, a ≠ c ∧ b ≠ c ∧ det (v a,u a) (v b,u b) (v c,u c) ≠ 0 := by
  filter_upwards [(h.opponents (τ (g.hit a b)) a).compl_mem_cofinite,
    (Set.finite_singleton a).compl_mem_cofinite,
    (Set.finite_singleton b).compl_mem_cofinite] with c hc ha hb
  have hac : a ≠ c := fun hh => ha hh.symm
  have hbc : b ≠ c := fun hh => hb hh.symm
  refine ⟨hac,hbc,?_⟩
  rw [det_formula h.injective,h.sec hac,h.sec hab]
  exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (h.injective.ne hab.symm))
    (sub_ne_zero.mpr (h.injective.ne hac.symm))) (sub_ne_zero.mpr (fun he => hc ⟨hac,he⟩))

end Directions.BandGap.Lift.Tail
