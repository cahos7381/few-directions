/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Windows.AngleWitness

/-!
# Comparing projections in one regular size class
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Angles

open Wiring Rank.Projection
variable {P A X U Y : Finset ℂ} {K n M C B D H L R S T q k m t i j a b : ℕ}
  {x y z u p w : ℂ} {e : ℂ × ℂ}

def steep (x u : ℂ) := 2*|(u-x).re| ≤ |(u-x).im|

theorem steep_lower (hu : steep x u) {s : ℝ} (hs : |s| ≤ 1) :
    ‖u-x‖ ≤ 4*|level s (u-x)| := by
  have h : |s*(u-x).re| ≤ |(u-x).re| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hs
  have hh := abs_add_le (level s (u-x)) (s*(u-x).re)
  unfold level at hh ⊢
  rw [sub_add_cancel] at hh
  unfold steep at hu
  linarith only [hu,h,hh,Complex.norm_le_abs_re_add_abs_im (u-x),abs_nonneg (u-x).re]

theorem level_upper (u : ℂ) {s : ℝ} (hs : |s| ≤ 1) :
    |level s u| ≤ 2*‖u‖ := by
  rw [level,two_mul]
  apply (abs_sub _ _).trans
  have h : |s*u.re| ≤ |u.re| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hs
  exact add_le_add (Complex.abs_im_le_norm _) (h.trans (Complex.abs_re_le_norm _))

theorem steep_compare (hx : x ∈ P) (hu : steep x u) (hd : Doubles P x u)
    (hh : scale P x p = scale P x u) {s : ℝ} (hs : |s| ≤ 1) :
    |level s (p-x)| ≤ 128*|level s (u-x)| := by
  linarith only [level_upper (p-x) hs,same_scale hx hd hh,steep_lower hu hs]

theorem abs_level_eq (h : x.re ≠ y.re) (s : ℝ) :
    |level s (y-x)| = |slope x y-s| * |(y-x).re| := by
  have hf : slope x y*(y-x).re = (y-x).im := by
    simp only [Complex.sub_re,Complex.sub_im]
    rcases lt_or_gt_of_ne h with hl|hl
    · rw [slope_eq hl,div_mul_cancel₀ _ (sub_ne_zero.mpr hl.ne')]
    rw [slope_symm,slope_eq hl,←neg_sub x.re y.re,mul_neg,
      div_mul_cancel₀ _ (sub_ne_zero.mpr hl.ne'),neg_sub]
  rw [←abs_mul,sub_mul,hf]
  rfl

theorem flat_compare (hc : Rank.Projection.Clean P) (hx : x ∈ P)
    (hu : u ∈ P) (hp : p ∈ P) (hne : x ≠ u) (hnp : x ≠ p)
    (hf : ¬steep x u) (hd : Doubles P x u) (hh : scale P x p = scale P x u)
    {s : ℝ} (hs : |slope x p-s| ≤ |slope x u-s|) :
    |level s (p-x)| ≤ 128*|level s (u-x)| := by
  rw [abs_level_eq (hc.re_ne hx hp hnp),abs_level_eq (hc.re_ne hx hu hne),
    mul_left_comm (128:ℝ)]
  apply mul_le_mul hs _ (abs_nonneg _) (abs_nonneg _)
  unfold steep at hf
  linarith only [hf,Complex.norm_le_abs_re_add_abs_im (u-x),Complex.abs_re_le_norm (p-x),
    same_scale hx hd hh,abs_nonneg (u-x).re]

def options (P : Finset ℂ) (x : ℂ) (a b k : ℕ) :=
  P.filter fun u => x ≠ u ∧ Doubles P x u ∧ scale P x u = k ∧
    (tick P x u < a ∨ b ≤ tick P x u)

def Useful (P : Finset ℂ) (x : ℂ) (a b : ℕ) (U V : Finset ℂ) :=
  ∀ j, j < (slopeSet P).card → |tilt P j| ≤ 1 → a ≤ j → j < b →
    ∀ u ∈ U, ∃ p ∈ V, |level (tilt P j) (p-x)| ≤ 128*|level (tilt P j) (u-x)|

theorem tilt_left (hj : j < (slopeSet P).card) (hl : tick P x y < j) :
    slope x y ≤ tilt P j := by
  by_contra! h
  have he := Grid.rank_mono (slopeSet P) h.le
  rw [(tilt_rank hj).2] at he
  exact hl.not_ge he

theorem tilt_right (hj : j < (slopeSet P).card) (hl : j < tick P x y) :
    tilt P j ≤ slope x y := by
  by_contra! h
  have he := Grid.rank_mono (slopeSet P) h.le
  rw [(tilt_rank hj).2] at he
  exact hl.not_ge he

end Directions.BandGap.Lift.Angles
