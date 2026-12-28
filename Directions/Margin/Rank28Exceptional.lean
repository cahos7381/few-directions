module

public import Directions.Margin.Rank28Read

/-!
# A zero price for target atoms leaves only singleton and diffuse slices
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology ComplexConjugate

namespace Directions.Rank28

open Trace Trace.SampleScreen Trace.CutKernel Trace.Chord Trace.LayerBridge BandGap Mantle

variable {γ : Measure ℝ} [IsFiniteMeasure γ]

def atomPrice (γ : Measure ℝ) (x : ℝ × ℝ) : ENNReal :=
  if jump γ x.2 then 1 else 0

theorem atomPrice_meas (γ : Measure ℝ) [IsFiniteMeasure γ] :
    Measurable (atomPrice γ) :=
  Measurable.ite (jump_meas (B:=fun _ : ℝ × ℝ => γ) measurable_const measurable_snd)
    measurable_const measurable_const

theorem distance_meas : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (len p)) := by
  unfold len
  fun_prop

theorem collapsed (h : ¬ NullSingletonClass γ)
    (hp : (∫⁻ p, atomPrice γ p * ENNReal.ofReal (len p) ∂γ.prod γ) = 0) :
    ∀ᵐ p ∂γ.prod γ, len p = 0 := by
  obtain ⟨t,ht⟩ : ∃ t, γ {t} ≠ 0 := by
    by_contra! hn
    exact h ⟨hn⟩
  have he := (lintegral_eq_zero_iff ((atomPrice_meas γ).mul distance_meas)).mp hp
  have ha : ∀ᵐ x ∂γ, t=x := by
    filter_upwards [Measure.ae_ae_of_ae_prod he] with x hx
    have hv : atomPrice γ (x,t) * ENNReal.ofReal (len (x,t)) = 0 := by
      by_contra hh
      apply ht
      apply measure_mono_null _ (ae_iff.mp hx)
      rintro _ rfl
      exact hh
    simp only [atomPrice,jump_at ht,ite_true,one_mul,len,ENNReal.ofReal_eq_zero,
      abs_nonpos_iff,sub_eq_zero] at hv
    exact hv
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ha,
    Measure.quasiMeasurePreserving_snd.ae ha] with p hx hy
  show |p.2-p.1|=0
  rw [← hx,← hy,sub_self,abs_zero]

theorem weighted_or_zero (hi : Integrable id γ)
    (hp : (∫⁻ p, atomPrice γ p * ENNReal.ofReal (len p) ∂γ.prod γ) = 0) :
    (∫⁻ p, weight γ p * ENNReal.ofReal (len p) ∂γ.prod γ) =
      ENNReal.ofReal (2/3) * ∫⁻ p, ENNReal.ofReal (len p) ∂γ.prod γ := by
  by_cases h : NullSingletonClass γ
  · exact weighted_value hi
  rw [← lintegral_const_mul _ distance_meas]
  apply lintegral_congr_ae
  filter_upwards [collapsed h hp] with p hp
  rw [hp,ENNReal.ofReal_zero,mul_zero,mul_zero]

end Directions.Rank28
