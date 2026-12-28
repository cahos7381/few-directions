module

public import Directions.Margin.Mantle27TorusSeventyTwo

/-!
# Excluding rational branches and degenerate square probes at the double root
-/

@[expose] public section
noncomputable section
open Finset Polynomial
open scoped Classical

namespace Directions.Biquad
open Directions.Torsion

namespace Frame

variable {A : Frame} {G : Probe}

theorem twin_P (hr : A.r = 0) (hp : A.R = twin) : A.F.P = twin := by
  rw [A.eqP,hr,pow_zero,one_mul,hp]

theorem twin_nonsplit (hr : A.r = 0) (hp : A.R = twin) : ¬ A.F.Splits := by
  rintro ⟨N,D,hD,he⟩
  obtain ⟨g,n,d,hg,rfl,rfl,hc⟩ := Torsion.reduce (N:=N) hD
  have hd := right_ne_zero_of_mul hD
  have hh := Fibre.cancel_root hg he
  obtain ⟨hn,h₁,h₂,h₃⟩ := Fibre.split_degrees hc hd hh
  let L : ℂ[X] := X-C 1
  have hL : L^2 ∣ n*d := by
    apply dvd_trans _ h₃
    rw [twin_P hr hp]
    refine ⟨-1,?_⟩
    simp only [twin,L,map_neg,map_one,map_ofNat]
    ring
  have hshort {B Q : ℂ[X]} (h : B ≠ 0) (hdeg : B.natDegree ≤ 1)
      (hco : IsCoprime B Q) (hs : L^2 ∣ B*Q) (hl : L ∣ B) : False := by
    obtain ⟨z,hz⟩ := hl
    rw [hz] at hco
    have h₄ := (hco.of_mul_left_left.pow_left).dvd_of_dvd_mul_right hs
    have h₅ := natDegree_le_of_dvd h₄ h
    rw [natDegree_pow,natDegree_X_sub_C] at h₅
    omega
  rcases (prime_X_sub_C (1:ℂ)).dvd_or_dvd
      ((dvd_pow_self L (by decide : 2 ≠ 0)).trans hL) with h|h
  · exact hshort hn h₁ hc hL h
  exact hshort hd h₂ hc.symm (by rwa [mul_comm]) h

theorem probe_nonzero_sq (hu : G.U ≠ 0) : G.U.comp (X^2) ≠ 0 := by
  intro hq
  have hd := congrArg natDegree hq
  rw [natDegree_comp,natDegree_X_pow,natDegree_zero] at hd
  obtain ⟨z,hz⟩ := natDegree_eq_zero.mp (show G.U.natDegree = 0 by omega)
  rw [← hz,C_comp] at hq
  exact hu (hz.symm.trans hq)

theorem global_parity (hv : G.U ≠ 0) (hz : A.sqD G = 0) (x : ℂ) :
    (A.F.J.eval (-x)*A.F.P.eval x)^2 = (A.F.J.eval x*A.F.P.eval (-x))^2 := by
  let W := (A.F.J.comp (-X)*A.F.P)^2-(A.F.J*A.F.P.comp (-X))^2
  have hw : X*G.U.comp (X^2)*W = 0 := by
    apply Polynomial.funext
    intro z
    simp only [W,eval_mul,eval_pow,eval_sub,eval_comp,eval_neg,eval_X,eval_zero]
    by_cases hz' : z = 0
    · rw [hz',zero_mul,zero_mul]
    by_cases hu : G.U.eval (z^2) = 0
    · rw [hu,mul_zero,zero_mul]
    rw [parity_of_zero hz hz' hu,sub_self,mul_zero]
  have h := (mul_eq_zero.mp hw).resolve_left (mul_ne_zero X_ne_zero (probe_nonzero_sq hv))
  have he := congrArg (eval x) h
  simpa only [W,eval_sub,eval_mul,eval_pow,eval_comp,eval_neg,eval_X,eval_zero,sub_eq_zero] using he

theorem twin_sq_ne (hr : A.r = 0) (hp : A.R = twin)
    (hu : G.U ≠ 0) : A.sqResult G ≠ 0 := by
  intro hz
  have hh := A.sq_identity G
  rw [hz,mul_zero] at hh
  have hD := (mul_eq_zero.mp (zero_root (twin_nonsplit hr hp) hh).1).resolve_left A.F.hj
  have h := global_parity hu hD 1
  rw [twin_P hr hp,twin_value,twin_value] at h
  have h₀ : A.F.J.eval 1 ≠ 0 := by
    intro h₀
    obtain ⟨a,b,hab⟩ := A.F.cop
    have ht := congrArg (eval 1) hab
    simp [h₀,twin_P hr hp,twin_value] at ht
  norm_num at h
  exact (pow_ne_zero 2 (mul_ne_zero h₀ (by norm_num : (4:ℂ) ≠ 0))) h.symm

end Frame

end Directions.Biquad
