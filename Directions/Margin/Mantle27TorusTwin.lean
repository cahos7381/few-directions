module

public import Directions.Margin.Mantle27TorusAnchor

/-!
# An integral quadratic fixed under cyclotomic transport
-/

@[expose] public section
noncomputable section
open Finset Polynomial
open scoped Classical

namespace Directions.Biquad
open Directions.Torsion

def twin : ℂ[X] := C (-1)*X^2+C 2*X+C (-1)

theorem twin_degree : twin.natDegree = 2 := natDegree_quadratic (by norm_num)

theorem twin_zero : twin.eval 0 = -1 := by simp [twin]

theorem twin_zero_ne : twin.eval 0 ≠ 0 := by rw [twin_zero];norm_num

theorem twin_value (x : ℂ) : twin.eval x = -(x-1)^2 := by
  simp only [twin,eval_add,eval_mul,eval_C,eval_pow,eval_X]
  ring

theorem twin_div : twin ∣ twin.comp (X^2) := by
  refine ⟨(X+1)^2,?_⟩
  simp only [twin,add_comp,mul_comp,pow_comp,C_comp,X_comp]
  simp only [map_neg,map_one,map_ofNat]
  ring

theorem moved_twin (f : ℂ →+ ℂ) (c : ℂ) :
    Probe.moved f (C c*twin) = C (f c)*twin := by
  by_cases hc : c = 0
  · simp [hc,Probe.moved]
  rw [Probe.moved,natDegree_C_mul hc,twin_degree]
  have h₀ : twin.coeff 0 = -1 := by rw [coeff_zero_eq_eval_zero,twin_zero]
  have h₁ : twin.coeff 1 = 2 := by
    simp only [twin,coeff_add,coeff_X_pow,coeff_C,coeff_C_mul,coeff_X]
    norm_num
  have h₂ : twin.coeff 2 = -1 := by
    simp only [twin,coeff_add,coeff_X_pow,coeff_C,coeff_C_mul,coeff_X]
    norm_num
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,coeff_C_mul,h₀,h₁,h₂,
    mul_neg,mul_one,mul_two,map_add,map_neg]
  simp only [twin,map_neg,map_one,map_ofNat]
  ring

namespace Frame

variable {A : Frame} {G : Probe} {S : Finset (ℂ × ℂ)} {x y : ℂ}

theorem twin_sign (hr : A.r = 0) (hp : A.R = twin)
    {s t z : ℂ} (hs : Sign s) (ht : t ≠ 0) (hz : z ≠ 0)
    (hu : G.U = C z*twin) (ha : A.Agrees (G.scale A.r s t)) : s = 1 := by
  rcases hs with rfl|rfl
  · rfl
  obtain ⟨w,_,he,_⟩ := ha
  have he' := congrArg (eval 1) he
  simp only [Probe.scale,hr,hp,hu,eval_mul,eval_C,eval_comp,eval_X,mul_one,pow_zero,
    twin_value,sub_self,zero_pow (by decide : 2 ≠ 0),neg_zero,mul_zero] at he'
  have hv : -((-1:ℂ)-1)^2 ≠ 0 := by norm_num
  exact (mul_ne_zero (by simpa using pow_ne_zero 2 ht : (1:ℂ)*t^2 ≠ 0)
    (mul_ne_zero hz hv) he').elim

theorem twin_scale (hu : G.U = C x*twin) (hw : G.W = C y*twin) (t : ℂ) :
    twin ∣ (G.scale 0 1 t).U.comp (X^2) ∧
    twin ∣ (G.scale 0 1 t).W.comp (X^2) := by
  simp only [Probe.scale,hu,hw,map_one,one_mul,comp_X,mul_comp,C_comp]
  exact ⟨dvd_mul_of_dvd_right (dvd_mul_of_dvd_right twin_div _) _,
    dvd_mul_of_dvd_right (dvd_mul_of_dvd_right twin_div _) _⟩

end Frame
end Directions.Biquad
