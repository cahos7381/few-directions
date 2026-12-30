module

public import Addenda.Asymptotics.Escape28Cascade

/-!
# Arbitrary denominator powers, with common selectors, on the actual plane
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Real

namespace Directions.BandGap.Escape28.Radial

open Slab Trace Kinetic

variable {W a b r z x t L D d : ℝ} {μ ν R P Q : Measure ℝ} {k : NNReal}

theorem Joint.signed (h : Joint L R μ t) (hd : 1 ≤ d) (hpq : P+Q = μ) :
    let ζ := sliceMiddle μ t
    d*energy ζ R+energy ζ (μ-ζ) ≤
      L*t+(d-1)*(75/83*L*t)+(energy P P+energy Q Q)/2 := by
  have hv : energy (sliceMiddle μ t) R ≤ 75/83*L*t :=
    (le_add_of_nonneg_right (div_nonneg (energy_nonneg ..) (by norm_num))).trans h.2.1
  dsimp only
  linarith only [h.2.2 P Q hpq,mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr hd)]

theorem Joint.cubic (h : Joint L R μ t) (hd : 2 ≤ d) :
    let ζ := sliceMiddle μ t
    d*energy ζ R+energy ζ (μ-ζ) ≤ d*(75/83*L*t) := by
  dsimp only
  linarith only [mul_le_mul_of_nonneg_left h.2.1 (show 0 ≤ d by linarith),
    mul_nonneg (sub_nonneg.mpr hd) (energy_nonneg (sliceMiddle μ t) (μ-sliceMiddle μ t))]

theorem Joint.scale [IsFiniteMeasure R] [IsFiniteMeasure μ] (h : Joint D R μ t)
    (ha : 0 < a) (hk : 0 < k) (ht : 0 ≤ t) (hl : k*a*D ≤ L) (b : ℝ) :
    Joint L (push k a b R) (push k a b μ) (k*t) := by
  have := isFiniteMeasure_of_le _ (middle_le μ t)
  have hm := (push_split (k := k) (a := a) (b := b) (middle_le μ t)).2
  have hi : IsFiniteMeasure (push k a b μ) := by unfold push; infer_instance
  have hp : 0 ≤ (k:ℝ)^2*a := by positivity
  have he := mul_le_mul_of_nonneg_right hl (show 0 ≤ (k:ℝ)*t by positivity)
  dsimp only [Joint]
  rw [middle_push ha hk,push_mass,h.1,hm,push_energy _ _ ha.le,push_energy _ _ ha.le]
  refine ⟨rfl,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_left h.2.1 hp,he]
  intro P Q hpq
  let F := push k⁻¹ a⁻¹ (-(a⁻¹*b))
  have := isFiniteMeasure_of_le _ ((Measure.le_add_right (μ := P) le_rfl).trans hpq.le)
  have := isFiniteMeasure_of_le _ ((Measure.le_add_left (μ := Q) le_rfl).trans hpq.le)
  have hf : F P+F Q = μ := by unfold F; rw [← push_plus,hpq,unpush ha hk]
  have hu := mul_le_mul_of_nonneg_left (h.2.2 _ _ hf) hp
  have hE (ρ : Measure ℝ) [IsFiniteMeasure ρ] :
      energy ρ ρ = (k:ℝ)^2*a*energy (F ρ) (F ρ) := by
    have : IsFiniteMeasure (F ρ) := by unfold F push; infer_instance
    rw [← push_energy (k := k) (b := b) _ _ ha.le]
    unfold F
    rw [repush ha hk]
  rw [hE P,hE Q]
  linarith only [hu,he]

theorem Cascade.scale [IsFiniteMeasure R] (h : Cascade D R)
    (ha : 0 < a) (hk : 0 < k) (hl : k*a*D ≤ L) (b : ℝ) :
    Cascade L (push k a b R) := by
  intro μ hs t ht ht'
  have hi : IsFiniteMeasure (push k a b R) := by unfold push; infer_instance
  have := isFiniteMeasure_of_le _ hs
  let F := push k⁻¹ a⁻¹ (-(a⁻¹*b))
  have h₁ := (push_split (k := k⁻¹) (a := a⁻¹) (b := -(a⁻¹*b)) hs).1
  rw [unpush ha hk] at h₁
  have hk' : 0 < (k:ℝ) := hk
  have h₂ : t/(k:ℝ) ≤ mass (F μ) := by
    unfold F
    rw [push_mass,NNReal.coe_inv,inv_mul_eq_div]
    exact div_le_div_of_nonneg_right ht' hk'.le
  have h₃ := div_nonneg ht hk'.le
  have := isFiniteMeasure_of_le _ h₁
  have hh := (h _ h₁ _ h₃ h₂).scale ha hk h₃ hl b
  rwa [repush ha hk,mul_div_cancel₀ _ hk'.ne'] at hh

theorem row_cascade (a s b : ℝ) : Cascade (cost s) (row a s b) := by
  rcases le_or_gt (widthSq a s b) 0 with hh|hh
  · rw [row_empty hh]
    intro μ hs t ht ht'
    rw [le_antisymm hs (Measure.zero_le μ),show mass 0 = 0 by simp [mass]] at ht'
    rw [le_antisymm ht' ht]
    exact Joint.zero ..
  rw [row_eq hh]
  have hk : 0 < multiple a s b := by
    change 0 < width a s b*(2/π)
    exact mul_pos (row_normal hh).1 (by positivity)
  exact (chord_cascade ⟨hh,width_le ..⟩ (by
    rw [mul_div_cancel₀ _ (by positivity : 2*widthSq a s b ≠ 0)])).scale
    (row_normal hh).1 hk (row_cost hh).le _

theorem cascade_input (a : ℝ) :
    ∀ᵐ z ∂Trace.Chord.parameterArea, Cascade (lineDensity angles z.1)
      (Trace.CutKernel.field (plane a) 1 z) := by
  have hh : ∀ᵐ z ∂Trace.Chord.parameterArea, lineDensity angles z.1 = cost z.1 :=
    Measure.quasiMeasurePreserving_fst.ae cost_ae
  filter_upwards [field_equal a,hh] with z hz hd
  rw [hz,hd]
  exact row_cascade a _ _

end Directions.BandGap.Escape28.Radial

namespace Directions

open Slab Trace Kinetic BandGap.Escape28.Radial

/-- A single explicit central quantile selection, increasing in the
prescribed mass and independent of the signs, succeeds on this disk. -/
theorem jamison_escape_cascade :
    ∃ (ρ : Measure (ℝ × ℝ)) (Λ : Measure ℝ), IsProbabilityMeasure ρ ∧ IsFiniteMeasure Λ ∧
      ρ ≪ volume ∧ Λ ≪ volume ∧ Setting ρ Λ Λ 1 ∧ Slab.mass Λ = 83/50 ∧
      ∀ a : ℝ, ∀ᵐ z ∂Trace.Chord.parameterArea,
        Cascade (lineDensity Λ z.1) (Trace.CutKernel.field (lowered ρ a) 1 z) := by
  refine ⟨plane 0,angles,probability,finite_angles,planar_ac 0,angles_ac,jamison_escape_disk,
    angle_mass,?_⟩
  intro a
  rw [shifted_plane]
  exact cascade_input a

end Directions
