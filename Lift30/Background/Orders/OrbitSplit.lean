module

public import Lift30.Background.Orders.OrbitPhase

/-!
# A split double fan has at most two matched first endpoints
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Torsion

variable {ι : Type*} {S T : Finset ι} {x y : ι → ℂ} {p q u v t w : ℂ} {h m : ℕ}

open Polynomial

variable {N D : ℂ[X]}

theorem base_den (hc : IsCoprime N D) (he : poly p q N D = 0) : D.eval 0 ≠ 0 := by
  intro hd
  have hn := congrArg (eval 0) he
  simp [poly,mid,den,num,hd] at hn
  obtain ⟨r,s,h⟩ := hc
  have hh := congrArg (eval 0) h
  simp [hn,hd] at hh

theorem through_zero (hs : Splits p q) :
    ∃ N D : ℂ[X], IsCoprime N D ∧ poly p q N D = 0 ∧ N.eval 0 = 0 ∧ D.eval 0 ≠ 0 := by
  obtain ⟨N,D,hD,he⟩ := hs
  obtain ⟨g,n,d,hg,rfl,rfl,hc⟩ := reduce (N := N) hD
  have hr := cancel hg he
  have hd := base_den hc hr
  by_cases hn : n.eval 0 = 0
  · exact ⟨n,d,hc,hr,hn,hd⟩
  have hq : n.eval 0 = q*d.eval 0 := by
    have h := congrArg (eval 0) hr
    simp [poly,mid,num,den] at h
    apply mul_left_cancel₀ hn
    linear_combination h
  let f := -(mid p q*d+den p*n)
  let w := den p*d
  have hw : w ≠ 0 := mul_ne_zero (den_ne _) (right_ne_zero_of_mul hD)
  have hf : poly p q f w = 0 := by
    unfold poly at hr ⊢
    unfold f w
    linear_combination (den p)^2*hr
  have h₀ : f.eval 0 = 0 := by simp [f,mid,num,den,hq]
  have hd' : w.eval 0 ≠ 0 := by simpa [w,den] using hd
  obtain ⟨r,a,b,hg',hf',hw',hc'⟩ := reduce (N := f) hw
  rw [hf',eval_mul] at h₀
  rw [hw',eval_mul] at hd'
  rw [hf',hw'] at hf
  exact ⟨a,b,hc',cancel hg' hf,(mul_eq_zero.mp h₀).resolve_left (left_ne_zero_of_mul hd'),
    right_ne_zero_of_mul hd'⟩

theorem matched_norm (ht : ‖t‖ = 1) (hw : ‖w‖ = 1) (ho : ‖p‖ ≠ 1)
    (hr : rel p q t w) (he : poly p q N D = 0) : ‖N.eval t‖ = ‖D.eval t‖ := by
  have hv := congrArg (eval t) he
  simp only [poly,den,num,mid,eval_add,eval_sub,eval_mul,eval_pow,eval_X,eval_C,
    eval_one,eval_zero] at hv
  have ha := fan_value ht ho
  have hf : (N.eval t-w*D.eval t)*(w*N.eval t+fan p t*D.eval t) = 0 := by
    unfold rel at hr
    apply mul_left_cancel₀ ha.1
    linear_combination w*hv - N.eval t * D.eval t * hr +
      (N.eval t-w*D.eval t)*D.eval t*ha.2
  have hn : ‖fan p t‖ = 1 := code_norm (sub_ne_zero.mpr (fun h => ho (h ▸ ht)))
  rcases mul_eq_zero.mp hf with h|h
  · rw [sub_eq_zero.mp h,norm_mul,hw,one_mul]
  have hi := congrArg (fun z : ℂ => ‖z‖) (add_eq_zero_iff_eq_neg.mp h)
  simpa only [norm_mul,hw,hn,one_mul,norm_neg] using hi


theorem half_circle {a b c : ℂ} (ht : ‖t‖ = 1) (he : ‖c*t‖ = ‖a*t+b‖) :
    a*conj b*t^2+(a*conj a+b*conj b-c*conj c)*t+b*conj a = 0 := by
  have h : (a*t+b)*conj (a*t+b) = c*conj c := by
    rw [mul_conj,mul_conj,Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,
      ←he,norm_mul,ht,mul_one]
  rw [map_add,map_mul] at h
  linear_combination t*h - (a*t+b)*conj a*unit_conj ht

theorem Sample.split_two (a : Sample T x y p q h) (hs : Splits p q) : T.card ≤ 2 := by
  obtain ⟨N,D,hc,he,hn,hd⟩ := through_zero hs
  obtain ⟨hN,hD⟩ := small hc he a.nz' a.off'
  have hb : D.coeff 0 ≠ 0 := by simpa only [coeff_zero_eq_eval_zero] using hd
  have hn' : N.coeff 0 = 0 := by simpa only [coeff_zero_eq_eval_zero] using hn
  have hnorm (i) (hi : i ∈ T) :
      ‖N.coeff 1*x i‖ = ‖D.coeff 1*x i + D.coeff 0‖ := by
    have hf := matched_norm (a.arc.left i hi) (a.arc.right i hi) a.off (a.eqn i hi) he
    rw [eq_X_add_C_of_natDegree_le_one hN,eq_X_add_C_of_natDegree_le_one hD] at hf
    simpa only [eval_mul,eval_add,eval_C,eval_X,hn',add_zero] using hf
  by_contra! ht
  obtain ⟨i,hi,j,hj,k,hk,hij,hik,hjk⟩ := two_lt_card.mp ht
  have hh (t) (h : t ∈ T) := half_circle (a.arc.left t h) (hnorm t h)
  have hv := Grid.quadratic_vanish (fun e => hij (a.fst hi hj e))
    (fun e => hik (a.fst hi hk e)) (fun e => hjk (a.fst hj hk e)) (hh i hi) (hh j hj) (hh k hk)
  have hz : D.coeff 1 = 0 :=
    (mul_eq_zero.mp hv.1).resolve_right (by simpa using hb)
  have hnz : N.coeff 1 ≠ 0 := by
    intro e
    have h := hnorm i hi
    simp [e,hz] at h
    exact hb (norm_eq_zero.mp h.symm)
  have hf : (Form.mk (D.coeff 1) (D.coeff 0) (N.coeff 1) (N.coeff 0)).Proper := by
    change D.coeff 1 * N.coeff 0 ≠ D.coeff 0 * N.coeff 1
    rw [hn',mul_zero]
    exact Ne.symm (mul_ne_zero hb hnz)
  have hm := mixed hf a.off a.ne (by
    rw [←eq_X_add_C_of_natDegree_le_one hN,←eq_X_add_C_of_natDegree_le_one hD]
    exact he)
  exact hm.1.elim (fun h => h hz) (fun h => h hn')

end Torsion

end Directions
