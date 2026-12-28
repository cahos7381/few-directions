module

public import Directions.Reduction.BandGapAtomGraph

/-!
# The normalized limit has mass off every affine line
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter
open scoped Topology

open Wiring Wiring.Sectors

variable {μ : Measure ℂ} [IsProbabilityMeasure μ]
variable {P : ℕ → Finset ℂ} {B : ℝ}

theorem det_cont (u : ℂ) : Continuous (det u) :=
  (continuous_const.mul continuous_im).sub (continuous_const.mul continuous_re)

omit [IsProbabilityMeasure μ] in
theorem det_moments (hl : EmpiricalLimit P μ) (hp : ∀ i, (P i).Nonempty)
    (hn : ∀ i, Isotropic (P i)) {u : ℂ} (hu : ‖u‖ = 1) :
    (∫ z, det u z ∂μ) = 0 ∧ (∫ z, det u z ^ 2 ∂μ) = 1 := by
  constructor
  · refine tendsto_nhds_unique (real_empirical_limit hl _ (det_cont u))
      (Tendsto.congr' (Eventually.of_forall fun i => ?_) tendsto_const_nhds)
    dsimp only
    rw [(hn i u hu).1, zero_div]
  refine tendsto_nhds_unique (real_empirical_limit hl _ ((det_cont u).pow 2))
    (Tendsto.congr' (Eventually.of_forall fun i => ?_) tendsto_const_nhds)
  change 1 = mass (P i) (det u) / (P i).card
  have hpos : (0:ℝ) < (P i).card := by exact_mod_cast card_pos.mpr (hp i)
  rw [(hn i u hu).2, div_self hpos.ne']

theorem det_nonconstant (hl : EmpiricalLimit P μ) (hp : ∀ i, (P i).Nonempty)
    (hn : ∀ i, Isotropic (P i)) {u : ℂ} (hu : ‖u‖ = 1) (b : ℝ) :
    ¬ ∀ᵐ z ∂μ, det u z = b := by
  intro h
  obtain ⟨h₁,h₂⟩ := det_moments hl hp hn hu
  have he := (integral_congr_ae h).symm.trans h₁
  have hs : (fun z => det u z ^ 2) =ᵐ[μ] (fun _ => b ^ 2) :=
    h.mono fun _ hz => congrArg (· ^ 2) hz
  have hf := (integral_congr_ae hs).symm.trans h₂
  simp at he
  simp [he] at hf

theorem rayLine_det {u p z : ℂ} (hu : ‖u‖ = 1) :
    z ∈ rayLine p (code u) ↔ det u z = det u p := by
  by_cases h : z = p
  · subst z
    simp [rayLine]
  have hu' : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  rw [rayLine_code h, eq_comm, code_eq_iff_det hu' (sub_ne_zero.mpr h), det_diff, sub_eq_zero]

theorem positive_complement (hl : EmpiricalLimit P μ) (hp : ∀ i, (P i).Nonempty)
    (hn : ∀ i, Isotropic (P i)) (p d : ℂ) :
    μ (rayLine p d)ᶜ ≠ 0 := by
  intro h
  have ha : ∀ᵐ z ∂μ, z ∈ rayLine p d := mem_ae_iff.mpr h
  by_cases h₁ : ∀ᵐ z ∂μ, z = p
  · exact det_nonconstant hl hp hn norm_one (det 1 p) (h₁.mono fun z hz => congrArg _ hz)
  have hx : ∃ z ∈ rayLine p d, z ≠ p := by
    by_contra! hs
    exact h₁ (ha.mono hs)
  obtain ⟨z,hz,hne⟩ := hx
  let u := (z-p) / (↑‖z-p‖ : ℂ)
  have hn' := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
  have hu : ‖u‖ = 1 := by
    unfold u
    rw [norm_div, Complex.norm_of_nonneg (norm_nonneg _), div_self hn']
  have hv : code u = d := by
    rw [← (rayLine_code hne).mp hz, show u = (‖z-p‖)⁻¹ • (z-p) by
      rw [real_smul, ofReal_inv, mul_comm, ← div_eq_mul_inv]]
    exact code_smul _ (inv_ne_zero hn')
  rw [← hv] at ha
  exact det_nonconstant hl hp hn hu (det u p) (ha.mono fun _ h' => (rayLine_det hu).mp h')

end BandGap

end Directions
