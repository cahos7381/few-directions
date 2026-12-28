module

public import Directions.Reduction.JamisonHankelWindow
public import Directions.Reduction.JamisonCubicGrowth

/-!
# Normalized directional forms on the entire circle
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Bearing

open scoped Classical Topology Matrix
open Wiring Jet Plex Frost Fekete Filter MeasureTheory
variable {v x y z u d : ℂ} {P A S : Finset ℂ} {l n : ℕ}

/-- Oriented choice of phase for a direction coded by the square of a unit complex number. -/
def form (v d : ℂ) := ((v + I)*d + (v - I))/2

def kernel (v d : ℂ) := Real.log ‖form v d‖

def potential (Λ : Measure ℂ) (v : ℂ) := ∫ d, kernel v d ∂Λ

def factor (P : Finset ℂ) (v : ℂ) := ∏ d∈codes P, form v d

def constant (P : Finset ℂ) := ∏ t∈slopeSet P, (conj (axis t))⁻¹

theorem form_code (v : ℂ) (hx : x≠0) : form v (code x) = project v x / conj x := by
  have hc : conj x ≠ 0 := by simpa using hx
  rw [form,code]
  field_simp
  apply Complex.ext <;> simp [project] <;> ring

theorem form_wrap (v : ℂ) (t : ℝ) :
    form v (wrap t) = (v-t)/conj (axis t) := by
  rw [wrap,form_code v (axis_ne t),project,axis_re,axis_im,ofReal_one,one_mul]

theorem form_ne (hv : v.im≠0) (hd : ‖d‖ = 1) : form v d ≠ 0 := by
  intro he
  have hg : (v + I)*d = -(v - I) :=
    eq_neg_of_add_eq_zero_left ((div_eq_zero_iff.mp he).resolve_right (by norm_num))
  have h := congrArg norm hg
  rw [norm_mul,hd,mul_one,norm_neg] at h
  have hk := congrArg (fun r : ℝ => r^2) h
  simp only [Complex.sq_norm,Complex.normSq_apply,add_re,add_im,sub_re,sub_im,I_re,I_im] at hk
  exact hv (by linarith)

theorem form_joint : Continuous (fun p : ℂ × ℂ => form p.1 p.2) := by unfold form;fun_prop

theorem norm_direction (hx : x∈codes P) : ‖x‖=1 := by
  obtain ⟨p,_,q,_,hne,rfl⟩ := mem_codes.mp hx
  exact code_norm (sub_ne_zero.mpr hne)

theorem chart_code (hp : Regular P) (hx : x∈codes P) : wrap (chart x)=x := by
  obtain ⟨p,hp',q,hq,hne,rfl⟩ := mem_codes.mp hx
  have hn : (p-q).re≠0 := by rw [sub_re];exact sub_ne_zero.mpr (hp.re_ne hp' hq hne)
  rw [chart_slope hn,wrap_slope hn]

theorem factor_ne (hv : v.im≠0) (P : Finset ℂ) : factor P v≠0 := by
  apply prod_ne_zero_iff.mpr
  exact fun _ hd => form_ne hv (norm_direction hd)

theorem factor_polynomial (hp : Regular P) (v : ℂ) :
    factor P v = constant P * (Vista.rays P).eval v := by
  rw [constant,Vista.rays_value,←prod_mul_distrib,slopeSet,
    prod_image (fun x hx y hy he => by rw [←chart_code hp hx,←chart_code hp hy,he])]
  refine prod_congr rfl fun x hx => ?_
  have ht := form_wrap v (chart x)
  rw [chart_code hp hx,div_eq_mul_inv,mul_comm] at ht
  exact ht

end Bearing

end Directions
