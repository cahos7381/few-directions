module

public import Directions.Margin.Mantle27TorusGraph

/-!
# The linear intersection test for the rectangle and diamond
-/

@[expose] public section
noncomputable section
open Finset Polynomial
open scoped Classical

namespace Directions.Biquad
open Directions.Torsion

structure Probe where
  U : ℂ[X]
  V : ℂ[X]
  W : ℂ[X]

structure Probe.Valid (G : Probe) (k : ℕ) : Prop where
  hu : G.U ≠ 0
  du : G.U.natDegree ≤ k
  dv : G.V.natDegree ≤ 2
  dw : G.W.natDegree ≤ k

def Probe.Holds (G : Probe) (r : ℕ) (x y : ℂ) : Prop :=
  x^r * (G.U.eval x * y^2 + G.W.eval x) + G.V.eval x*y = 0

/-- The factor X^r is common to the top and bottom coefficients.
We use r = 0 on the original rectangle and r = 1 on the quotient diamond. -/
structure Frame where
  F : Fibre
  r : ℕ
  R : ℂ[X]
  eqP : F.P = X^r*R

namespace Frame

variable {A : Frame} {G : Probe} {S : Finset (ℂ × ℂ)} {x y : ℂ}

def price (A : Frame) := 2*A.R.natDegree+4

theorem valP (A : Frame) (x : ℂ) : A.F.P.eval x = x^A.r*A.R.eval x := by
  rw [A.eqP,eval_mul,eval_pow,eval_X]

theorem rne (A : Frame) : A.R ≠ 0 := by
  have h := A.F.hp
  rw [A.eqP] at h
  exact right_ne_zero_of_mul h

theorem copRJ (A : Frame) : IsCoprime A.R A.F.J := by
  have h := A.F.cop
  rw [A.eqP] at h
  exact h.of_mul_left_right

def Agrees (A : Frame) (G : Probe) : Prop :=
  ∃ z : ℂ, z ≠ 0 ∧ G.U = C z*A.R ∧ C A.F.d * G.V = -(C z*A.F.J) ∧
    C A.F.d * G.W = C z*C A.F.f*A.R

theorem agrees_of_zero (hv : G.Valid A.R.natDegree)
    (hD : G.U*A.F.J+C A.F.d*A.R*G.V = 0)
    (hE : C A.F.f*G.U-C A.F.d*G.W = 0) : A.Agrees G := by
  have hdiv : A.R ∣ G.U := by
    apply A.copRJ.dvd_of_dvd_mul_right
    refine ⟨-C A.F.d*G.V,?_⟩
    linear_combination hD
  obtain ⟨q,hq⟩ := hdiv
  have hu := hv.hu
  rw [hq] at hu
  have hn := right_ne_zero_of_mul hu
  have hd := hv.du
  rw [hq,natDegree_mul A.rne hn] at hd
  have hz : q.natDegree = 0 := by omega
  obtain ⟨z,rfl⟩ := natDegree_eq_zero.mp hz
  have hv' : C A.F.d * G.V = -(C z*A.F.J) := by
    apply mul_left_cancel₀ A.rne
    rw [hq] at hD
    linear_combination hD
  refine ⟨z,C_ne_zero.mp hn,by rw [hq,mul_comm],hv',?_⟩
  rw [hq] at hE
  linear_combination -hE

theorem Agrees.implies (ha : A.Agrees G) (hg : G.Holds A.r x y) : A.F.Holds x y := by
  obtain ⟨z,hz,h₁,h₂,h₃⟩ := ha
  have hv := congrArg (eval x) h₂
  have hw := congrArg (eval x) h₃
  simp only [eval_mul,eval_neg,eval_C] at hv hw
  unfold Probe.Holds at hg
  rw [h₁,eval_mul,eval_C] at hg
  unfold Fibre.Holds
  rw [valP]
  apply mul_left_cancel₀ hz
  linear_combination A.F.d*hg-y*hv-x^A.r*hw

theorem zero_root {F : Fibre} {N D : ℂ[X]} (hs : ¬ F.Splits) (he : F.poly N D = 0) :
    D = 0 ∧ N = 0 := by
  have hd : D = 0 := by
    by_contra h
    exact hs ⟨N,D,h,he⟩
  exact ⟨hd,by simpa [Fibre.poly,hd,F.hd,F.hp] using he⟩

theorem linear (hv : G.Valid A.R.natDegree) (hn : ¬ A.F.Splits)
    (he : ∀ p ∈ S, A.F.Holds p.1 p.2) (hy : ∀ p ∈ S, p.2 ≠ 0)
    (hc : A.price < S.card) (hg : ∀ p ∈ S, G.Holds A.r p.1 p.2) :
    A.Agrees G := by
  let D := G.U*A.F.J+C A.F.d*A.R*G.V
  let E := C A.F.f*G.U-C A.F.d*G.W
  let N := A.F.P*E
  let R := C A.F.d*A.F.P^2*E^2-A.F.J*E*D+C A.F.f*D^2
  have hR : A.F.poly N D = A.F.P*R := by
    unfold Fibre.poly N R
    ring
  have hdeg : R.natDegree ≤ A.price := by
    have h₁ := hv.du
    have h₂ := hv.dv
    have h₃ := hv.dw
    have h₄ := A.F.dp
    have h₅ := A.F.dj
    unfold R price E D
    compute_degree
    omega
  have hl : ∀ p ∈ S, D.eval p.1*p.2 = N.eval p.1 := by
    intro p hp
    have hh := he p hp
    have hj := hg p hp
    unfold Fibre.Holds at hh
    unfold Probe.Holds at hj
    rw [valP] at hh
    simp only [N,D,E,eval_mul,eval_add,eval_sub,eval_C,valP]
    linear_combination A.F.d*A.R.eval p.1*hj-G.U.eval p.1*hh
  have hzero : R = 0 := by
    by_contra hr
    exact hc.not_ge ((Fibre.resultant_bound hr hR he hy
      (fun p hp => Fibre.val_ne (he p hp) (hy p hp)) hl).trans hdeg)
  rw [hzero,mul_zero] at hR
  obtain ⟨hd,hn'⟩ := zero_root hn hR
  exact agrees_of_zero hv hd ((mul_eq_zero.mp hn').resolve_left A.F.hp)

end Frame
end Directions.Biquad
