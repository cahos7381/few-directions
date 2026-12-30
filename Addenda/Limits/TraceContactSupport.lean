module

public import Addenda.Limits.JamisonBandGapTracePolar

/-!
# A supporting linear function determines the Cauchy principal value at a light point
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter Metric
open scoped Topology ENNReal Classical
variable {μ ν ξ η : Measure ℂ} {z x h a b : ℂ} {r s R A B C D δ ε : ℝ}
    {S T : Set ℂ} {F G : ℂ → ℂ} {L : ℂ × ℂ → ℂ}

/-- A first-order lower support with complex gradient a. -/
def lowerSlope (μ : Measure ℂ) (z a : ℂ) : Prop :=
  (∀ᶠ x in 𝓝 z, LogRegular μ x) ∧ ∀ ε : ℝ, 0 < ε →
    ∀ᶠ x in 𝓝 z, ((x-z)*a).re - ε*‖x-z‖ ≤ planeLog μ x - planeLog μ z

theorem slope_of_contact (h : ∀ᶠ x in 𝓝 z, LogRegular μ x)
    (hf : HasDerivAt F a z)
    (hm : IsLocalMin (fun x => planeLog μ x - (F x).re) z) : lowerSlope μ z a := by
  refine ⟨h,fun ε he => ?_⟩
  change ∀ᶠ x in 𝓝 z, planeLog μ z - (F z).re ≤ planeLog μ x - (F x).re at hm
  filter_upwards [hm,(hasDerivAt_iff_isLittleO.mp hf).bound he] with x hx hb
  change ‖F x - F z - (x-z)*a‖ ≤ ε*‖x-z‖ at hb
  have h₁ := (re_le_norm (-(F x - F z - (x-z)*a))).trans (by rw [norm_neg])
  simp only [neg_re,sub_re] at h₁ ⊢
  linarith

theorem slope_inequality [IsFiniteMeasure μ] (hs : lowerSlope μ z a) (he : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), r * ‖truncatedCauchy μ z r - a‖ ≤
      (∫ w, ringLog z (2*r) w ∂μ) + quadraticTail μ z r + ε*r := by
  obtain ⟨δ,hδ,hinc⟩ := Metric.eventually_nhds_iff.mp (hs.1.and (hs.2 ε he))
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
  obtain ⟨h,hh,ht⟩ := opposite_increment (truncatedCauchy μ z r-a) hr.1
  obtain ⟨hl,hb⟩ := hinc (y:=z+h) (by rw [dist_eq_norm,add_sub_cancel_left];exact hh.trans_lt hr.2)
  rw [add_sub_cancel_left] at hb
  have hu := potential_increment_bound hr.1 hh hs.1.self_of_nhds hl
  rw [mul_sub,sub_re] at ht
  linarith only [ht,hu,hb,mul_le_mul_of_nonneg_left hh he.le]

theorem slope_principal [IsFiniteMeasure μ] (hs : lowerSlope μ z a)
    (hd : ZeroLineDensity μ z) :
    Tendsto (truncatedCauchy μ z) (𝓝[>] 0) (𝓝 a) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  have ha : 0 < ε/18 := by positivity
  obtain ⟨R,hR,hl⟩ := light_eventually hd ha
  have h₀ : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have ht : Tendsto (fun r : ℝ => (4 * μ.real Set.univ / R^2)*r)
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [id_eq,mul_zero] using h₀.const_mul (4 * μ.real Set.univ / R^2)
  filter_upwards [slope_inequality hs (show 0 < ε/3 by positivity),
    Ioc_mem_nhdsGT (show 0 < R/2 by positivity),
    ht.eventually (gt_mem_nhds (show 0 < ε/3 by positivity))] with r hb hr hu
  have hr₀ := hr.1
  have h₂ : 0 < 2*r := by positivity
  have h3 := add_le_add (light_near hl ha.le h₂ (by linarith [hr.2]))
    (light_tail hl ha.le hR hr₀)
  rw [dist_eq_norm,← mul_lt_mul_iff_right₀ hr₀]
  apply hb.trans_lt
  apply lt_of_le_of_lt (add_le_add_left h3 _)
  calc
    _ = r * (ε/3 + ε/3 + (4 * μ.real Set.univ/R^2)*r) := by ring
    _ < r * ε := mul_lt_mul_of_pos_left (by linarith) hr₀

end BandGap

end Directions
