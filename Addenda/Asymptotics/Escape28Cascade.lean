module

public import Addenda.Asymptotics.Escape28Middle

/-!
# A nested family passing simultaneous signed and cubic tests

The second (cubic) bound holds already at the angular budget 3/2.  The
first-power test uses 83/50.  The same selector works for every splitting
of the mask, without seeing its signs.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter

namespace Directions.BandGap.Escape28.Radial

open Slab Trace

variable {W a b r z x t L : ℝ} {μ ν R P Q : Measure ℝ}

def Joint (L : ℝ) (R μ : Measure ℝ) (t : ℝ) : Prop :=
  let ζ := sliceMiddle μ t
  mass ζ = t ∧
  energy ζ R + energy ζ (μ-ζ)/2 ≤ 75/83*L*t ∧
  ∀ P Q : Measure ℝ, P+Q = μ →
    energy ζ R + energy ζ (μ-ζ) ≤ L*t + (energy P P + energy Q Q)/2

def Cascade (L : ℝ) (R : Measure ℝ) : Prop :=
  ∀ μ : Measure ℝ, μ ≤ R → ∀ t : ℝ, 0 ≤ t → t ≤ mass μ → Joint L R μ t

theorem Joint.zero (L : ℝ) (R μ : Measure ℝ) : Joint L R μ 0 := by
  have hzero (ν : Measure ℝ) : energy 0 ν = 0 := by simp [energy]
  simp only [Joint,middle_zero,show mass 0 = 0 by simp [mass],hzero,mul_zero,zero_div,
    add_zero,zero_add,le_refl,true_and]
  exact fun P Q _ => div_nonneg (add_nonneg (energy_nonneg ..) (energy_nonneg ..)) (by norm_num)

theorem cubic_square (W z : ℝ) :
    2*W*(G W z+A W z) = 3/2-(W*(1-z)^2-3*(1-W))^2/6 := by
  unfold G pot H A
  ring

theorem center_cost [IsFiniteMeasure μ] (h : W ∈ Icc (0:ℝ) 1)
    (hz : 0 ≤ z) (hs : μ ≤ law W z (2-z)) :
    energy μ (chord W) ≤ mass μ * G W z := by
  have hsub : μ ≤ chord W := hs.trans (law_sub W hz (by linarith))
  have he : energy μ (chord W) = ∫ x, G W x ∂μ := by
    apply integral_congr_ae
    exact (zone hsub).mono fun _ hx => chord_value h ⟨hx.1.le,hx.2⟩
  have hh : ∀ᵐ x ∂μ, G W x ≤ G W z :=
    ((law_mem ..).filter_mono (ae_mono hs)).mono fun _ hx => G_center h hx.1.le hx.2
  rw [he]
  apply le_trans (integral_mono_ae (zone_int hsub _ (by unfold G pot H A; fun_prop))
    (integrable_const _) hh)
  rw [integral_const,smul_eq_mul]
  exact le_rfl

theorem nested [IsFiniteMeasure μ] (h : W ∈ Icc (0:ℝ) 1)
    (hs : μ ≤ chord W) (hr : 0 ≤ r) (hr' : r ≤ 1) (hm : mass μ = 2*H W r)
    (ht : 0 < t) (ht' : t ≤ mass μ) :
    let ζ := sliceMiddle μ t
    mass ζ = t ∧
    2*W*(energy ζ (chord W)+energy ζ (μ-ζ)/2) ≤ 3/2*t ∧
    2*W*(energy ζ (chord W)+energy ζ (μ-ζ)-endpoint W r) ≤ 83/50*t := by
  obtain ⟨z,hz,he⟩ := depth (W := W) hr (show 0 ≤ (mass μ-t)/2 by linarith) (by linarith)
  obtain ⟨a,b,ha,hab,hb,hl,hq,hζ,hsum⟩ := select h hs hz.1 ht (by linarith)
  let ζ := μ.restrict (Ioc a b)
  have hz' : z ≤ 1 := hz.2.trans hr'
  have hm' : t = 2*(H W r-H W z) := by linarith
  have hsub : ζ ≤ law W z (2-z) :=
    (restriction hs).trans (Measure.restrict_mono (Ioc_subset_Ioc ha hb) le_rfl)
  have hi := center_max h hz.1 hz.2 hr' hsub (hζ.trans hm')
  have ho : energy ζ (μ-ζ) ≤ 2*t*A W z := by
    have he' : μ-ζ = μ.restrict (Ioc 0 a)+μ.restrict (Ioc b 2) := by
      calc
        _ = μ.restrict (Ioc 0 a)+μ.restrict (Ioc b 2)+ζ-ζ :=
          congrArg (· - ζ) hsum
        _ = _ := Measure.add_sub_cancel
    rw [he',outside_energy hs hl hq,hζ]
    have h₁ := first_lower h ⟨hz.1,hz'⟩ (Measure.restrict_le_self.trans hs) hl
    have h₂ := first_upper h ⟨hz.1,hz'⟩ (Measure.restrict_le_self.trans hs) hq
    linarith only [mul_le_mul_of_nonneg_left h₁ ht.le,mul_le_mul_of_nonneg_left h₂ ht.le]
  have hmid : sliceMiddle μ t = ζ := by
    have ha' := hz.1.trans ha
    have hb' : b ≤ 2 := by linarith [hz.1]
    rw [rank_mass _ ha',initial hs] at hl
    rw [rank_mass _ hb',terminal hs] at hq
    exact middle_interval hs ⟨ha',hab.trans hb'⟩ ⟨ha'.trans hab,hb'⟩ (by linarith) (by linarith)
  simp only [hmid]
  refine ⟨hζ,?_,?_⟩
  · have hc := center_cost h hz.1 hsub
    rw [show mass ζ = t from hζ] at hc
    have htot : energy ζ (chord W)+energy ζ (μ-ζ)/2 ≤ (G W z+A W z)*t := by
      linarith only [hc,ho]
    apply le_trans (mul_le_mul_of_nonneg_left htot (mul_nonneg (by norm_num) h.1))
    rw [← mul_assoc,cubic_square]
    exact mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) ht.le
  have htotal : energy ζ (chord W)+energy ζ (μ-ζ)-endpoint W r ≤ score W r z := by
    rw [hm'] at ho
    unfold score endpoint
    unfold reach at hi
    linarith only [hi,ho]
  apply le_trans (mul_le_mul_of_nonneg_left htotal (mul_nonneg (by norm_num) h.1))
  rw [hm']
  linarith only [symmetric h.1 h.2 hz.1 hz.2 hr']

theorem chord_cascade (h : W ∈ Ioc (0:ℝ) 1) (hL : 83/50 ≤ 2*W*L) :
    Cascade L (chord W) := by
  intro μ hs t ht ht'
  have := isFiniteMeasure_of_le _ hs
  rcases ht.eq_or_lt with he|he
  · rw [← he]
    exact Joint.zero ..
  have hW : W ∈ Icc (0:ℝ) 1 := ⟨h.1.le,h.2⟩
  have hu := mass_mono hs
  rw [chord_mass hW] at hu
  obtain ⟨r,hr,hr'⟩ := depth (W := W) (show (0:ℝ) ≤ 1 by norm_num)
    (show 0 ≤ mass μ/2 from div_nonneg (mass_pos _) (by norm_num)) (by linarith)
  have hm : mass μ = 2*H W r := by linarith
  obtain ⟨hz,hc,hh⟩ := nested hW hs hr.1 hr.2 hm he ht'
  have hB := mul_le_mul_of_nonneg_right hL ht
  have hpos : 0 < 2*W := by linarith [h.1]
  refine ⟨hz,?_,?_⟩
  · apply le_of_mul_le_mul_left _ hpos
    linarith only [hc,hB]
  intro P Q hpq
  have hs' : P+Q ≤ chord W := hpq.le.trans hs
  have hp : P ≤ chord W := (Measure.le_add_right le_rfl).trans hs'
  have hq : Q ≤ chord W := (Measure.le_add_left le_rfl).trans hs'
  have := isFiniteMeasure_of_le _ hp
  have := isFiniteMeasure_of_le _ hq
  rw [← hpq,mass_add] at hm
  have hf : endpoint W r ≤ (energy P P+energy Q Q)/2 := by
    linarith only [mask_floor hW hp hr.1,mask_floor hW hq hr.1,congrArg (price W r * ·) hm]
  apply le_trans _ (add_le_add_right hf _)
  apply le_of_mul_le_mul_left _ hpos
  linarith only [hh,hB]

end Directions.BandGap.Escape28.Radial
