module

public import Addenda.Asymptotics.Escape28Masks

/-!
# A single monotone selector on every fractional mask

The selector depends on the mask and the requested mass alone. It uses
the original line CDF, without choosing among possible inverse quantiles.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter

namespace Directions.BandGap.Escape28.Radial

open Slab Trace

variable {W a b r z x t L : ℝ} {μ ν P Q : Measure ℝ} {k : NNReal}

def sliceMiddle (μ : Measure ℝ) (t : ℝ) : Measure ℝ :=
  μ.restrict (lineCDF μ ⁻¹' Ioc ((mass μ-t)/2) ((mass μ+t)/2))

theorem middle_le (μ : Measure ℝ) (t : ℝ) : sliceMiddle μ t ≤ μ :=
  Measure.restrict_le_self

theorem middle_zero (μ : Measure ℝ) : sliceMiddle μ 0 = 0 := by simp [sliceMiddle]

theorem middle_mono (μ : Measure ℝ) : Monotone (sliceMiddle μ) := by
  intro x y hxy
  exact Measure.restrict_mono (Set.preimage_mono (Ioc_subset_Ioc (by linarith) (by linarith))) le_rfl

theorem rank_cut [IsFiniteMeasure μ] (hs : μ ≤ chord W) (ha : a ∈ Icc (0:ℝ) 2) :
    ∀ᵐ x ∂μ, lineCDF μ x ≤ lineCDF μ a ↔ x ≤ a := by
  have : NullSingletonClass μ :=
    ⟨fun x => nonpos_iff_eq_zero.mp ((hs _).trans_eq (measure_singleton x))⟩
  let E := Icc (0:ℝ) 2 ∩ {x | lineCDF μ x = lineCDF μ a}
  have he : IsCompact E :=
    isCompact_Icc.inter_right (isClosed_eq (lineCDF_cont μ) continuous_const)
  have ha' : a ∈ E := ⟨ha,rfl⟩
  obtain ⟨b,hb,hmax⟩ := he.exists_isGreatest ⟨a,ha'⟩
  have hnull : μ (Ioc a b) = 0 := by
    rw [← measureReal_eq_zero_iff,lineCDF_Ioc (hmax ha'),show lineCDF μ b = _ from hb.2,sub_self]
  have hn : ∀ᵐ x ∂μ, x ∉ Ioc a b := by simpa only [ae_iff,not_not,ofPred_mem_eq] using hnull
  filter_upwards [hn,zone hs] with x hx hu
  refine ⟨fun hh => ?_,fun hh => lineCDF_mono μ hh⟩
  by_contra! h
  exact hx ⟨h,hmax ⟨⟨hu.1.le,hu.2⟩,le_antisymm hh (lineCDF_mono μ h.le)⟩⟩

theorem middle_interval [IsFiniteMeasure μ] (hs : μ ≤ chord W)
    (ha : a ∈ Icc (0:ℝ) 2) (hb : b ∈ Icc (0:ℝ) 2)
    (hl : lineCDF μ a = (mass μ-t)/2) (hr : lineCDF μ b = (mass μ+t)/2) :
    sliceMiddle μ t = μ.restrict (Ioc a b) := by
  unfold sliceMiddle
  rw [← hl,← hr]
  apply Measure.restrict_congr_set
  filter_upwards [rank_cut hs ha,rank_cut hs hb] with x hx hy
  change (lineCDF μ a < lineCDF μ x ∧ lineCDF μ x ≤ lineCDF μ b) ↔ (a < x ∧ x ≤ b)
  simp only [← not_le,hx,hy]

theorem rank_push (ha : 0 < a) (k : NNReal) (b : ℝ) (μ : Measure ℝ) (x : ℝ) :
    lineCDF (push k a b μ) (a*x+b) = k*lineCDF μ x := by
  have he : (fun y : ℝ => a*y+b) ⁻¹' Iic (a*x+b) = Iic x := by
    ext y
    simp only [Set.mem_preimage,mem_Iic,add_le_add_iff_right,mul_le_mul_iff_right₀ ha]
  rw [lineCDF,push,measureReal_nnreal_smul_apply,
    map_measureReal_apply (affine_measurable _ _) measurableSet_Iic,he,lineCDF]

theorem middle_push [IsFiniteMeasure μ] (ha : 0 < a) (hk : 0 < k) (b t : ℝ) :
    sliceMiddle (push k a b μ) (k*t) = push k a b (sliceMiddle μ t) := by
  have : IsFiniteMeasure (push k a b μ) := by unfold push; infer_instance
  have hm : MeasurableSet (lineCDF (push k a b μ) ⁻¹'
      Ioc ((mass (push k a b μ)-k*t)/2) ((mass (push k a b μ)+k*t)/2)) :=
    measurableSet_Ioc.preimage (lineCDF_mono (push k a b μ)).measurable
  unfold sliceMiddle
  change ((k • Measure.map (fun y : ℝ => a*y+b) μ) : Measure ℝ).restrict _ = _
  rw [Measure.restrict_smul,Measure.restrict_map (affine_measurable _ _) hm]
  unfold push
  congr 3
  ext x
  change lineCDF (Trace.push k a b μ) (a*x+b) ∈ Ioc ((mass (Trace.push k a b μ)-k*t)/2)
      ((mass (Trace.push k a b μ)+k*t)/2) ↔ _
  rw [rank_push ha,push_mass]
  have hk' : 0 < (k:ℝ) := hk
  simp only [Set.mem_preimage,mem_Ioc,← mul_sub,← mul_add,mul_div_assoc,
    mul_lt_mul_iff_right₀ hk',mul_le_mul_iff_right₀ hk']

end Directions.BandGap.Escape28.Radial
