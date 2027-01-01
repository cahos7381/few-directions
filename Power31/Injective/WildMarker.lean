/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Injective.RankUniform

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average

namespace Drawing
variable {B : ℝ} {x : State B} {μ : Measure (State B)}

variable {z u : ℤ → ℝ} {i k j : ℤ}


open _root_.Lift30.Row
variable {L : ℝ}

def squash (z : ℝ) := z/(1+|z|)

theorem squash_bound (z : ℝ) : |squash z| < 1 := by
  rw [squash,abs_div,abs_of_pos (show (0:ℝ)<1+|z| by positivity)]
  exact (div_lt_one (by positivity)).mpr (by linarith)

theorem squash_continuous : Continuous squash :=
  continuous_id.div (continuous_const.add continuous_id.abs) (by intros; positivity)

theorem squash_strict : StrictMono squash := by
  intro a b hab
  unfold squash
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  rcases le_or_gt b 0 with hb|hb
  · rw [abs_of_nonpos hb,abs_of_nonpos (hab.le.trans hb)]
    linarith
  rw [abs_of_pos hb]
  rcases le_or_gt 0 a with ha|ha
  · rw [abs_of_nonneg ha]; linarith
  rw [abs_of_neg ha]
  nlinarith

def bandVal (L t : ℝ) : ℝ :=
  if |t| < L then (t/L)/2 else 7/8+squash t/8

theorem bandVal_out {t : ℝ} (h : ¬|t| < L) :
    3/4 < bandVal L t ∧ bandVal L t < 1 := by
  rw [bandVal,ite_eq_right h]
  constructor <;> linarith only [abs_lt.mp (squash_bound t)]

theorem bandVal_in {t : ℝ} (h : |t| < L) : |bandVal L t| < 1/2 := by
  have hp := lt_of_le_of_lt (abs_nonneg t) h
  rw [bandVal,ite_eq_left h,abs_div,abs_div,abs_of_pos hp,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact div_lt_div_of_pos_right ((div_lt_one hp).mpr h) (by norm_num)

theorem bandVal_bound (L t : ℝ) : |bandVal L t| ≤ 1 := by
  by_cases h : |t| < L
  · linarith only [bandVal_in h]
  exact abs_le.mpr (by constructor <;> linarith only [bandVal_out h])

theorem bandVal_injective (L : ℝ) : Injective (bandVal L) := by
  intro a b he
  by_cases ha : |a| < L <;> by_cases hb : |b| < L
  · rw [bandVal,bandVal,ite_eq_left ha,ite_eq_left hb] at he
    exact (div_left_inj₀ (lt_of_le_of_lt (abs_nonneg a) ha).ne').mp
      ((div_left_inj₀ (by norm_num : (2:ℝ) ≠ 0)).mp he)
  · linarith only [he,abs_lt.mp (bandVal_in ha),bandVal_out hb]
  · linarith only [he,bandVal_out ha,abs_lt.mp (bandVal_in hb)]
  rw [bandVal,bandVal,ite_eq_right ha,ite_eq_right hb] at he
  exact squash_strict.injective (by linarith)

theorem bandVal_measurable (L : ℝ) : Measurable (bandVal L) :=
  Measurable.ite (measurableSet_lt continuous_abs.measurable measurable_const)
    ((measurable_id.div_const _).div_const _)
    (measurable_const.add (squash_continuous.measurable.div_const _))

def marker (x : State B) (L : ℝ) (i : ℤ) : Speed :=
  ⟨bandVal L (velocity x i),abs_le.mp (bandVal_bound ..)⟩

theorem marker_measurable (h : (system B).Stationary μ) (L : ℝ) (i : ℤ) :
    Measurable fun x : State B => marker x L i :=
  ((bandVal_measurable L).comp (velocity_measurable h i)).subtype_mk

theorem marker_eq (x : State B) (L : ℝ) (i : people x L) :
    (marker x L i:ℝ) = along x L i/2 :=
  ite_eq_left i.property

theorem marker_small (x : State B) (L : ℝ) (i : people x L) :
    |(marker x L i:ℝ)| < 1/2 := bandVal_in i.property

theorem marker_large (hi : i ∉ people x L) : 3/4 < (marker x L i:ℝ) :=
  (bandVal_out hi).1

theorem mark_space (x : State B) (L : ℝ) (k i : ℤ) :
    marker ((system B).space.move k x) L i = marker x L (i+k) := by
  simp only [marker,velocity_space]

theorem mark_root (x : State B) (L : ℝ) (t k i : ℤ) :
    marker ((system B).root x t k) L ((system B).rank x t i-k) = marker x L i := by
  simp only [marker,velocity_root]

theorem Intact.mark_injective (h : Intact x) (L : ℝ) : Injective (marker x L) :=
  fun _ _ he => h.injective (bandVal_injective L (congrArg Subtype.val he))

theorem Intact.along_injective (h : Intact x) (L : ℝ) : Injective (along x L) := by
  intro i k he
  exact Subtype.ext <| h.mark_injective L <| Subtype.ext (by rw [marker_eq,marker_eq,he])

theorem along_lt (x : State B) (L : ℝ) (i : people x L) : |along x L i| < 1 := by
  have hm := marker_small x L i
  rw [marker_eq,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at hm
  linarith

end Drawing
end Directions.BandGap.Lift.Rank.Wild
