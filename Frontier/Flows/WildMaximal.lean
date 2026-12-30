/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.WildCut

/-!
# Uniform approximation of every finite average on almost every orbit
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average

namespace Truncation
variable {X : Type*} {f : X → ℝ} {T S : X → X}

variable [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

theorem maximal (hT : MeasurePreserving T μ μ) (hm : Measurable f)
    (hi : Integrable f μ) {ε : ℝ} (he : 0 < ε) :
    ∀ᵐ x ∂μ, ∀ᶠ L in atTop, ∀ n,
      |birkhoffAverage ℝ T f n x - birkhoffAverage ℝ T (keep f L) n x| ≤ ε := by
  let A := {x | ¬∀ᶠ L in atTop, ∀ n,
      |birkhoffAverage ℝ T f n x - birkhoffAverage ℝ T (keep f L) n x| ≤ ε}
  rw [ae_iff]
  change μ A = 0
  rw [← measureReal_eq_zero_iff]
  by_contra hn
  have hp := mul_pos (lt_of_le_of_ne measureReal_nonneg (Ne.symm hn)) he
  obtain ⟨L,hL⟩ := ((loss_tendsto hm hi).eventually (gt_mem_nhds hp)).exists
  let B := {x | 0 < birkhoffSumSup T (loss f L - fun _ => ε) x}
  have hab : A ⊆ B := by
    intro x hx
    by_contra h
    exact hx (by
      filter_upwards [eventually_ge_atTop L] with M hM
      intro n
      exact le_of_not_gt (fun hh => h (excess he hM hh)))
  have hl := loss_integrable hm hi L
  have hg : 0 ≤ ∫ x in B, (loss f L - (fun _ => ε) : X → ℝ) x ∂μ :=
    setIntegral_birkhoffSumSup_nonneg μ hT (hl.sub (integrable_const ε))
  simp only [Pi.sub_apply] at hg
  rw [integral_sub hl.integrableOn (integrable_const ε),setIntegral_const,smul_eq_mul] at hg
  have hge : μ.real A * ε ≤ ∫ x, loss f L x ∂μ :=
    (mul_le_mul_of_nonneg_right (measureReal_mono hab) he.le).trans <|
      (sub_nonneg.mp hg).trans <| setIntegral_le_integral hl
        (Eventually.of_forall fun x => (loss_bound f L x).1)
  exact hge.not_gt hL

theorem uniform (hT : MeasurePreserving T μ μ) (hm : Measurable f) (hi : Integrable f μ) :
    ∀ᵐ x ∂μ, ∀ ε : ℝ, 0 < ε → ∀ᶠ L in atTop, ∀ n,
      |birkhoffAverage ℝ T f n x - birkhoffAverage ℝ T (keep f L) n x| ≤ ε := by
  filter_upwards [ae_all_iff.mpr (fun k : ℕ => maximal hT hm hi
    (show (0:ℝ) < 1 / (k + 1 : ℝ) by positivity))] with x hx
  intro ε he
  obtain ⟨k,hk⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds he)).exists
  filter_upwards [hx k] with L hL
  exact fun n => (hL n).trans hk.le

end Truncation

end Directions.BandGap.Lift.Rank.Wild
