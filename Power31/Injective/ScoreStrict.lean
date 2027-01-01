/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Injective.ScoreIntegral

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average

namespace Drawing
variable {B : ℝ} {x : State B} {μ : Measure (State B)}

variable {z u : ℤ → ℝ} {i k j : ℤ}

open _root_.Lift30
namespace Score

variable {L m t c d : ℝ} {π : ProbabilityMeasure MacroPoint} {p : MacroPoint}

theorem residue_strict {a z : ℝ} (ha : a ≠ 0) (hcd : c < d) :
    residue a z d < residue a z c := by
  rcases lt_or_gt_of_ne ha with hn|hp
  · exact mul_lt_mul_of_neg_left (squash_strict
      (sub_lt_sub_left (mul_lt_mul_of_neg_right hcd hn) _)) hn
  exact mul_lt_mul_of_pos_left (squash_strict
    (sub_lt_sub_left (mul_lt_mul_of_pos_right hcd hp) _)) hp

theorem test_anti (hcd : c < d) (L m t : ℝ) (p : MacroPoint) :
    test L m t d p ≤ test L m t c p := by
  apply mul_le_mul_of_nonneg_left _ (cut_nonneg _)
  by_cases he : trim p.2.1-m = 0
  · simp [residue,he]
  exact (residue_strict he hcd).le

def Live (L m t : ℝ) (π : ProbabilityMeasure MacroPoint) :=
  ∃ p ∈ (π:Measure MacroPoint).support,
    0 < cut (L*(p.1-t*trim p.2.1)) ∧ trim p.2.1 ≠ m

theorem positive {f : MacroPoint → ℝ} (hc : Continuous f)
    (hi : Integrable f (π:Measure MacroPoint)) (hn : ∀ p, 0 ≤ f p)
    (hp : p ∈ (π:Measure MacroPoint).support) (he : 0 < f p) :
    0 < ∫ p, f p ∂(π:Measure MacroPoint) := by
  rw [integral_pos_iff_support_of_nonneg hn hi]
  exact (Measure.mem_support_iff_forall _).mp hp _
    (hc.continuousAt.eventually_ne he.ne')

theorem Live.strict (h : Live L m t π) : StrictAnti (net L m π t) := by
  intro c d hcd
  obtain ⟨p,hp,hcut,hne⟩ := h
  have hs : test L m t d p < test L m t c p :=
    mul_lt_mul_of_pos_left (residue_strict (sub_ne_zero.mpr hne) hcd) hcut
  have h₁ := test_int L m t c π
  have h₂ := test_int L m t d π
  have he := positive ((test_cont L m t c).sub (test_cont L m t d)) (h₁.sub h₂)
    (fun q => sub_nonneg.mpr (test_anti hcd L m t q)) hp (sub_pos.mpr hs)
  simp only [Pi.sub_apply,integral_sub h₁ h₂] at he
  exact sub_pos.mp he

def bulk (L m t : ℝ) (p : MacroPoint) :=
  cut (L*(p.1-t*trim p.2.1)) * |trim p.2.1-m|

theorem bulk_cont (L m t : ℝ) : Continuous (bulk L m t) := by
  have hc := cut_cont
  have ht := trim_cont
  unfold bulk
  fun_prop

theorem bulk_nonneg (L m t : ℝ) (p : MacroPoint) : 0 ≤ bulk L m t p :=
  mul_nonneg (cut_nonneg _) (abs_nonneg _)

theorem Live.positive (h : Live L m t π) :
    0 < ∫ p, bulk L m t p ∂(π:Measure MacroPoint) := by
  obtain ⟨p,hp,hcut,hne⟩ := h
  apply Score.positive (bulk_cont L m t) _ (bulk_nonneg L m t) hp
    (mul_pos hcut (abs_pos.mpr (sub_ne_zero.mpr hne)))
  apply (integrable_const (μ:=(π:Measure MacroPoint)) (1+|m|)).mono'
    (bulk_cont L m t).aestronglyMeasurable
  filter_upwards with p
  rw [Real.norm_eq_abs,abs_of_nonneg (bulk_nonneg ..)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (cut_bound _)).trans ((abs_sub _ _).trans
    (add_le_add_left (trim_bound _) _))

end Score
end Drawing
end Directions.BandGap.Lift.Rank.Wild
