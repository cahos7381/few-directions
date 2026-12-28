module

public import Directions.Reduction.HarmonicViewIdentify
public import Directions.Reduction.JamisonDirectionFields

/-!
# Relating the disk parameter to normalized directional forms
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace HarmonicView

open MeasureTheory Filter
open scoped Classical Topology
variable {μ ν : Measure ℂ} {v w x y z : ℂ} {r M : ℝ} {n m : ℕ}

open Bearing

def view (w : ℂ) := I*(1+w)/(1-w)

theorem one_minus (hw : ‖w‖<1) : 1-w≠0 := by
  apply sub_ne_zero.mpr
  rintro rfl
  simp at hw

theorem view_steps (hw : ‖w‖<1) :
    view w + I = 2*I/(1-w) ∧ view w - I = w*(view w+I) := by
  have hn := one_minus hw
  unfold view
  constructor <;> field_simp <;> ring

theorem view_nonreal (hw : ‖w‖<1) : (view w).im≠0 := by
  have he := (view_steps hw).1
  have hp : 0<‖view w+I‖ := norm_pos_iff.mpr (he ▸ by
    exact div_ne_zero (mul_ne_zero (by norm_num) I_ne_zero) (one_minus hw))
  have ht : ‖view w-I‖ < ‖view w+I‖ := by
    rw [(view_steps hw).2,norm_mul]
    exact mul_lt_of_lt_one_left hp hw
  have hl := (sq_lt_sq₀ (norm_nonneg _) hp.le).mpr ht
  intro h
  simp [Complex.sq_norm,Complex.normSq_apply,h] at hl

theorem view_form (hw : ‖w‖<1) (hz : ‖z‖=1) :
    Bearing.form (view w) z = I*z*(1+w*conj z)/(1-w) := by
  have hn := one_minus hw
  have hc : z * conj z = 1 := by rw [mul_conj,normSq_eq_norm_sq,hz];simp
  have h : z*(1+w*conj z) = z+w := by
    rw [mul_add,mul_one,mul_left_comm z w,hc,mul_one]
  rw [Bearing.form,mul_assoc I z,h,(view_steps hw).2,(view_steps hw).1]
  ring

theorem view_kernel (hw : ‖w‖<1) (hz : ‖z‖=1) :
    Bearing.kernel (view w) z = Real.log ‖1+w*conj z‖ - Real.log ‖1-w‖ := by
  rw [Bearing.kernel,view_form hw hz,norm_div,norm_mul,norm_mul,norm_I,hz,one_mul,one_mul,
    Real.log_div (norm_ne_zero_iff.mpr (denominator hw (by simpa using hz.le)))
      (norm_ne_zero_iff.mpr (one_minus hw))]

theorem view_origin (h : OnRing μ) : Bearing.potential μ I = 0 := by
  have he : Bearing.kernel I =ᵐ[μ] fun _ => (0:ℝ) := by
    filter_upwards [h] with z hz
    simpa [view] using view_kernel (show ‖(0:ℂ)‖<1 by simp) hz
  rw [Bearing.potential,integral_congr_ae he,integral_zero]

variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem view_potential (h : OnRing μ) (hw : ‖w‖<1) :
    Bearing.potential μ (view w) = (profile μ (fun z => conj z) w).re -
      μ.real Set.univ * Real.log ‖1-w‖ := by
  have hi : Integrable (fun x => Real.log ‖1+w*conj x‖) μ := by
    simp_rw [←Complex.log_re]
    exact (h.conjugate.log_int hw).re
  rw [h.conjugate.profile_re hw,Bearing.potential]
  have he : Bearing.kernel (view w) =ᵐ[μ]
      (fun x => Real.log ‖1+w*conj x‖ - Real.log ‖1-w‖) :=
    h.mono fun _ hx => view_kernel hw hx
  rw [integral_congr_ae he,integral_sub hi (integrable_const _),integral_const,smul_eq_mul]

theorem potential_identify (h : OnRing μ) (k : OnRing ν)
    (hm : μ.real Set.univ=ν.real Set.univ)
    (hl : ∀ v : ℂ, v.im≠0 → Bearing.potential ν v ≤ Bearing.potential μ v) :
    μ=ν := by
  refine profile_identify h k hm fun w hw => ?_
  have ht := hl _ (view_nonreal hw)
  rwa [view_potential h hw,view_potential k hw,hm,sub_le_sub_iff_right] at ht

omit [IsFiniteMeasure μ] in
theorem OnRing.scale (h : OnRing μ) (r : ℝ) : OnRing (ENNReal.ofReal r • μ) := by
  unfold OnRing at h ⊢
  rw [ae_iff] at h ⊢
  rw [smul_apply,h,smul_zero]

omit [IsFiniteMeasure μ] in
theorem three_halves [IsProbabilityMeasure μ] (h : OnRing μ) (k : OnRing ν)
    (hm : ν.real Set.univ=3/2)
    (hl : ∀ v : ℂ, v.im≠0 → 2*Bearing.potential ν v ≤ 3*Bearing.potential μ v) :
    ν = ENNReal.ofReal (3/2) • μ := by
  have : IsFiniteMeasure (ENNReal.ofReal (3/2) • μ) := by
    constructor
    rw [smul_apply,measure_univ,smul_eq_mul,mul_one]
    exact ENNReal.ofReal_lt_top
  symm
  refine potential_identify (h.scale _) k ?_ ?_
  · rw [hm,measureReal_def,smul_apply,measure_univ,smul_eq_mul,mul_one,
      ENNReal.toReal_ofReal (by norm_num)]
  · intro x hx
    rw [Bearing.potential,Bearing.potential,integral_smul_measure,smul_eq_mul,
      ENNReal.toReal_ofReal (by norm_num)]
    have hu := hl x hx
    unfold Bearing.potential at hu
    linarith

end HarmonicView

end Directions
