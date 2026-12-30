module

public import Addenda.Asymptotics.Escape28Scale

/-!
# Compression of an arbitrary mask towards its median

A submeasure of the chord law can be replaced by a single full interval of
the same mass without increasing its self-distance energy. The proof uses
the CDF energy identity after centering the depth coordinate at 1.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter

namespace Directions.BandGap.Escape28.Radial

open Slab Trace

variable {W a b x c r : ℝ} {μ ν : Measure ℝ}

def zeroCentre (μ : Measure ℝ) := push 1 1 (-1) μ

instance finite_centre (μ : Measure ℝ) [IsFiniteMeasure μ] : IsFiniteMeasure (zeroCentre μ) := by
  unfold zeroCentre push
  infer_instance

theorem centre_bounded (hs : μ ≤ chord W) : Slab.Bounded (zeroCentre μ) := by
  have hh : ∀ᵐ x ∂zeroCentre μ, x ∈ Icc (-3/2:ℝ) (3/2) := by
    rw [zeroCentre,push,one_smul]
    apply (ae_map_iff (affine_measurable _ _).aemeasurable measurableSet_Icc).mpr
    filter_upwards [zone hs] with x hx
    exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
  exact hh

theorem lane_centre (μ : Measure ℝ) [IsFiniteMeasure μ] (x : ℝ) :
    lane (zeroCentre μ) x = lineCDF μ (x+1)*(mass μ-lineCDF μ (x+1)) := by
  have hl : (zeroCentre μ).real (Iic x) = lineCDF μ (x+1) := by
    have he : (fun t : ℝ => 1*t+(-1)) ⁻¹' Iic x = Iic (x+1) := by
      ext t
      change 1*t+(-1) ≤ x ↔ t ≤ x+1
      constructor <;> intro h <;> linarith
    rw [zeroCentre,push,one_smul,Measure.real,Measure.map_apply (affine_measurable _ _)
      measurableSet_Iic,he]
    rfl
  have hm : mass (zeroCentre μ) = mass μ := by rw [zeroCentre,push_mass]; simp
  have hh := halves (zeroCentre μ) x
  rw [hm,hl] at hh
  rw [lane,hl,show (zeroCentre μ).real (Ioi x) = mass μ-lineCDF μ (x+1) by linarith]

theorem inward_energy [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hs : μ ≤ chord W) (hs' : ν ≤ chord W) (hm : mass ν = mass μ)
    (hc : lineCDF μ c = mass μ/2)
    (hl : ∀ x ≤ c, lineCDF ν x ≤ lineCDF μ x)
    (hr : ∀ x ≥ c, lineCDF μ x ≤ lineCDF ν x) :
    energy ν ν ≤ energy μ μ := by
  have h (x : ℝ) : lane (zeroCentre ν) x ≤ lane (zeroCentre μ) x := by
    rw [lane_centre,lane_centre,hm]
    rcases le_total (x+1) c with h|h
    · have he := lineCDF_mono μ h
      rw [hc] at he
      have hd := hl _ h
      linarith only [mul_nonneg (sub_nonneg.mpr hd)
        (show 0 ≤ mass μ-lineCDF μ (x+1)-lineCDF ν (x+1) by linarith)]
    have he := lineCDF_mono μ h
    rw [hc] at he
    have hd := hr _ h
    linarith only [mul_nonneg (sub_nonneg.mpr hd)
      (show 0 ≤ lineCDF ν (x+1)+lineCDF μ (x+1)-mass μ by linarith)]
  have hv : energy (zeroCentre ν) (zeroCentre ν) ≤ energy (zeroCentre μ) (zeroCentre μ) := by
    rw [cdf_energy (centre_bounded hs'),cdf_energy (centre_bounded hs)]
    exact mul_le_mul_of_nonneg_left (integral_mono (lane_integrable _) (lane_integrable _) h)
      (by norm_num)
  simpa only [zeroCentre,push_energy _ _ zero_le_one,NNReal.coe_one,one_pow,one_mul] using hv

theorem chord_cdf (h : W ∈ Icc (0:ℝ) 1) (hx : x ∈ Icc (0:ℝ) 2) :
    lineCDF (chord W) x = H W x := by
  have he := law_mass h hx.1
  have hr : (chord W).restrict (Ioc 0 x) = law W 0 x := by
    rw [chord,law,Measure.restrict_restrict_of_subset (Ioc_subset_Ioc le_rfl hx.2)]
    rfl
  rw [← hr,rank_mass _ hx.1,initial le_rfl,H_zero,sub_zero,sub_zero] at he
  exact he

theorem law_cdf (h : W ∈ Icc (0:ℝ) 1) (ha : a ≤ x) (hb : x ≤ b) :
    lineCDF (law W a b) x = H W x-H W a := by
  have he : Iic x ∩ Ioc a b = Ioc a x := by
    ext t
    exact ⟨fun ht => ⟨ht.2.1,ht.1⟩,fun ht => ⟨ht.2,ht.1,ht.2.trans hb⟩⟩
  rw [lineCDF,law,measureReal_restrict_apply measurableSet_Iic,he]
  have hu := law_mass h ha
  rwa [mass,law,measureReal_restrict_apply MeasurableSet.univ,univ_inter] at hu

theorem inward [IsFiniteMeasure μ] (h : W ∈ Icc (0:ℝ) 1) (hs : μ ≤ chord W)
    (ha : 0 ≤ a) (hac : a ≤ c) (hcb : c ≤ b) (hb : b ≤ 2)
    (hm : mass (law W a b) = mass μ)
    (hc : lineCDF μ c = mass μ/2)
    (hc' : lineCDF (law W a b) c = mass μ/2) :
    energy (law W a b) (law W a b) ≤ energy μ μ := by
  have hp := hac.trans hcb
  have he : Slab.Within (law W a b) a b := (law_mem ..).mono fun _ hx => ⟨hx.1.le,hx.2⟩
  have hi (x) (hx : x ∈ Icc a b) :
      lineCDF (law W a b) x = lineCDF (chord W) x-H W a := by
    rw [law_cdf h hx.1 hx.2,chord_cdf h ⟨ha.trans hx.1,hx.2.trans hb⟩]
  have hh := hi c ⟨hac,hcb⟩
  apply inward_energy hs (law_sub W ha hb) hm hc
  · intro x hx
    rcases le_or_gt a x with h'|h'
    · linarith only [lineCDF_incr hs hx,hc,hc',hh,hi x ⟨h',hx.trans hcb⟩]
    exact (left_zero he h').trans_le (lineCDF_bounds _ _).1
  intro x hx
  rcases le_or_gt x b with h'|h'
  · linarith only [lineCDF_incr hs hx,hc,hc',hh,hi x ⟨hac.trans hx,h'⟩]
  have hv := halves (law W a b) x
  rw [right_zero he h'.le,add_zero,hm] at hv
  exact (lineCDF_bounds _ _).2.trans_eq hv.symm

theorem compress [IsFiniteMeasure μ] (h : W ∈ Icc (0:ℝ) 1) (hs : μ ≤ chord W) :
    ∃ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧ b ≤ 2 ∧ mass (law W a b) = mass μ ∧
      energy (law W a b) (law W a b) ≤ energy μ μ := by
  have hm := mass_pos μ
  obtain ⟨c,hc,hc'⟩ := rank_at hs (show 0 ≤ mass μ/2 by linarith) (by linarith)
  have hl := lineCDF_le hs c
  rw [chord_cdf h hc,hc'] at hl
  have hr := lineCDF_incr hs hc.2
  rw [terminal hs,hc',chord_cdf h hc,chord_cdf h ⟨by norm_num,le_rfl⟩] at hr
  obtain ⟨a,ha,ha'⟩ := depth (W := W) hc.1
    (show 0 ≤ H W c-mass μ/2 by linarith) (by linarith)
  obtain ⟨b,hb,hb'⟩ := depth (W := W) (show (0:ℝ) ≤ 2 by norm_num)
    (show 0 ≤ H W c+mass μ/2 by linarith) (by linarith)
  have hh : c ≤ b := (H_mono h).le_iff_le.mp (by linarith)
  have hab := ha.2.trans hh
  have he : mass (law W a b) = mass μ := by rw [law_mass h hab]; linarith
  exact ⟨a,b,ha.1,hab,hb.2,he,inward h hs ha.1 ha.2 hh hb.2 he hc'
    (by rw [law_cdf h ha.2 hh]; linarith)⟩

end Directions.BandGap.Escape28.Radial
