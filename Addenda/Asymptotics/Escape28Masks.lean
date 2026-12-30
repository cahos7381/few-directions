module

public import Addenda.Asymptotics.Escape28Compress
public import Addenda.Asymptotics.Escape28Radial

/-!
# The same disk obstruction survives arbitrary pairs of fractional masks

The two masks P, Q need not be carried by intervals or have disjoint supports.
Only P + Q ≤ μ is required, and the selected mass can be any real value.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Real

namespace Directions.BandGap.Escape28.Radial

open Slab Trace Kinetic Trace.CutKernel Trace.Chord

variable {W a b r t D L : ℝ} {μ ν P Q : Measure ℝ} {k : NNReal}

def AllPairs (L : ℝ) (μ : Measure ℝ) :=
  ∀ P Q : Measure ℝ, P+Q ≤ μ → ∀ t : ℝ, 0 ≤ t → t ≤ mass P+mass Q → PassAt L μ P Q t

theorem mask_floor [IsFiniteMeasure μ] (h : W ∈ Icc (0:ℝ) 1)
    (hμ : μ ≤ chord W) (hr : 0 ≤ r) :
    endpoint W r+price W r*(mass μ-H W r) ≤ energy μ μ := by
  obtain ⟨a,b,ha,hab,hb,hm,he⟩ := compress h hμ
  apply le_trans _ he
  rw [← hm,self_energy h hab,law_mass h hab]
  exact compressed h ha hab hb hr

theorem mask_tests (h : W ∈ Ioc (0:ℝ) 1) (hL : 83/50 ≤ 2*W*L) :
    AllPairs L (chord W) := by
  intro P Q hs t ht ht'
  rcases ht.eq_or_lt with he|he
  · rw [← he]
    exact pass_zero ..
  have hp : P ≤ chord W := (Measure.le_add_right le_rfl).trans hs
  have hq : Q ≤ chord W := (Measure.le_add_left le_rfl).trans hs
  have := isFiniteMeasure_of_le _ hp
  have := isFiniteMeasure_of_le _ hq
  have hW : W ∈ Icc (0:ℝ) 1 := ⟨h.1.le,h.2⟩
  have hu := mass_mono hs
  rw [chord_mass hW] at hu
  obtain ⟨r,hr,hr'⟩ := depth (W := W) (show (0:ℝ) ≤ 1 by norm_num)
    (show 0 ≤ mass (P+Q)/2 from div_nonneg (mass_pos _) (by norm_num)) (by linarith)
  have hm : mass (P+Q) = 2*H W r := by linarith
  obtain ⟨ζ,hζ,hz,hh⟩ := action hW hs hr.1 hr.2 hm he (by rwa [mass_add])
  rw [mass_add] at hm
  have hf : endpoint W r ≤ (energy P P+energy Q Q)/2 := by
    linarith only [mask_floor hW hp hr.1,mask_floor hW hq hr.1,congrArg (price W r * ·) hm]
  refine ⟨ζ,hζ,hz,?_⟩
  have hv : energy ζ (chord W)+energy ζ (P+Q-ζ)-endpoint W r ≤ L*t := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*W by linarith [h.1])
    exact hh.trans ((mul_le_mul_of_nonneg_right hL he.le).trans_eq (mul_assoc ..))
  linarith only [hv,hf]

theorem unpush (ha : 0 < a) (hk : 0 < k) (b : ℝ) (μ : Measure ℝ) :
    push k⁻¹ a⁻¹ (-(a⁻¹*b)) (push k a b μ) = μ := by
  have he : (fun x : ℝ => a⁻¹*x+ -(a⁻¹*b)) ∘ (fun x => a*x+b) = id := by
    funext x
    dsimp
    rw [mul_add,inv_mul_cancel_left₀ ha.ne',add_neg_cancel_right]
  unfold Trace.push
  rw [Measure.map_smul _ (affine_measurable _ _).aemeasurable,
    Measure.map_map (affine_measurable _ _) (affine_measurable _ _),he,Measure.map_id,
    smul_smul,inv_mul_cancel₀ hk.ne',one_smul]

theorem repush (ha : 0 < a) (hk : 0 < k) (b : ℝ) (μ : Measure ℝ) :
    push k a b (push k⁻¹ a⁻¹ (-(a⁻¹*b)) μ) = μ := by
  have hh := unpush (inv_pos.mpr ha) (inv_pos.mpr hk) (-(a⁻¹*b)) μ
  rwa [inv_inv,inv_inv,mul_neg,mul_inv_cancel_left₀ ha.ne',neg_neg] at hh

theorem AllPairs.push_all [IsFiniteMeasure μ] (h : AllPairs D μ)
    (ha : 0 < a) (hk : 0 < k) (hl : k*a*D ≤ L) (b : ℝ) :
    AllPairs L (push k a b μ) := by
  intro P Q hs t ht ht'
  let F := push k⁻¹ a⁻¹ (-(a⁻¹*b))
  have hi : IsFiniteMeasure (push k a b μ) := by unfold Trace.push; infer_instance
  have := isFiniteMeasure_of_le _ hs
  have := isFiniteMeasure_of_le _ ((Measure.le_add_right (μ := P) le_rfl).trans hs)
  have := isFiniteMeasure_of_le _ ((Measure.le_add_left (μ := Q) le_rfl).trans hs)
  have h₁ := (push_split (k := k⁻¹) (a := a⁻¹) (b := -(a⁻¹*b)) hs).1
  rw [unpush ha hk,push_plus] at h₁
  have hk' : 0 < (k:ℝ) := hk
  have h₂ : t/(k:ℝ) ≤ mass (F P)+mass (F Q) := by
    unfold F
    rw [push_mass,push_mass,NNReal.coe_inv,← mul_add,inv_mul_eq_div]
    exact div_le_div_of_nonneg_right ht' hk'.le
  obtain hh := h _ _ h₁ _ (div_nonneg ht hk'.le) h₂
  have hg := scaled (b := b) ha.le (div_nonneg ht hk'.le) hl hh
  rwa [repush ha hk,repush ha hk,mul_div_cancel₀ _ hk'.ne'] at hg

theorem row_masks (a s b : ℝ) : AllPairs (cost s) (row a s b) := by
  rcases le_or_gt (widthSq a s b) 0 with hh|hh
  · rw [row_empty hh]
    intro P Q hs t ht ht'
    have hp : P = 0 := le_antisymm ((Measure.le_add_right le_rfl).trans hs) (Measure.zero_le _)
    have hq : Q = 0 := le_antisymm ((Measure.le_add_left le_rfl).trans hs) (Measure.zero_le _)
    rw [hp,hq,show mass 0 = 0 by simp [mass],add_zero] at ht'
    rw [le_antisymm ht' ht]
    exact pass_zero ..
  rw [row_eq hh]
  have hk : 0 < multiple a s b := by
    change 0 < width a s b*(2/π)
    exact mul_pos (row_normal hh).1 (by positivity)
  exact (mask_tests ⟨hh,width_le ..⟩ (by
    rw [mul_div_cancel₀ _ (by positivity : 2*widthSq a s b ≠ 0)])).push_all
    (row_normal hh).1 hk (row_cost hh).le _

theorem masks_input (a : ℝ) :
    ∀ᵐ z ∂parameterArea, AllPairs (lineDensity angles z.1) (field (plane a) 1 z) := by
  have hh : ∀ᵐ z ∂parameterArea, lineDensity angles z.1 = cost z.1 :=
    Measure.quasiMeasurePreserving_fst.ae cost_ae
  filter_upwards [field_equal a,hh] with z hz hd
  rw [hz,hd]
  exact row_masks a _ _

end Directions.BandGap.Escape28.Radial

namespace Directions

open Slab Trace Kinetic BandGap.Escape28.Radial

/-- Every measurable pair of fractional masks can be tested in each
good row, with exceptional rows independent of the masks and split mass. -/
theorem jamison_escape_fractional :
    ∃ (ρ : Measure (ℝ × ℝ)) (Λ : Measure ℝ), IsProbabilityMeasure ρ ∧ IsFiniteMeasure Λ ∧
      ρ ≪ volume ∧ Λ ≪ volume ∧ Setting ρ Λ Λ 1 ∧ Slab.mass Λ = 83/50 ∧
      ∀ a : ℝ, ∀ᵐ z ∂Trace.Chord.parameterArea,
        AllPairs (lineDensity Λ z.1) (Trace.CutKernel.field (lowered ρ a) 1 z) := by
  refine ⟨plane 0,angles,probability,finite_angles,planar_ac 0,angles_ac,jamison_escape_disk,
    angle_mass,?_⟩
  intro a
  rw [shifted_plane]
  exact masks_input a

end Directions
