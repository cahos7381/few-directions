module

public import Directions.Margin.Mantle27TorusLinear

/-!
# A vanishing square comparison forces a sign collision
-/

@[expose] public section
noncomputable section
open Finset Polynomial
open scoped Classical

namespace Directions.Biquad
open Directions.Torsion

namespace Frame

variable {A : Frame} {G : Probe} {S : Finset (ℂ × ℂ)} {x y : ℂ}

theorem find_nonzero (hv : G.Valid A.R.natDegree)
    (he : ∀ p ∈ S, A.F.Holds p.1 p.2) (hy : ∀ p ∈ S, p.2 ≠ 0)
    (hc : 2*A.price < S.card) :
    ∃ p ∈ S, G.U.eval (p.1^2) ≠ 0 := by
  by_contra! h
  let Q := G.U.comp (X^2)
  have hq : Q ≠ 0 := by
    intro hq
    have hd : Q.natDegree = 0 := by rw [hq,natDegree_zero]
    unfold Q at hd hq
    rw [natDegree_comp,natDegree_X_pow] at hd
    obtain ⟨z,hz⟩ := natDegree_eq_zero.mp (show G.U.natDegree = 0 by omega)
    rw [← hz,C_comp] at hq
    exact hv.hu (hz.symm.trans hq)
  have ht : Set.MapsTo (fun p : ℂ × ℂ => p.1) (S : Set (ℂ × ℂ))
      (Q.roots.toFinset : Set ℂ) := by
    intro p hp
    refine Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq).mpr ?_)
    change Q.eval p.1 = 0
    simp only [Q,eval_comp,eval_pow,eval_X,h p hp]
  have hcard : S.card ≤ 2*Q.natDegree := by
    rw [card_eq_sum_card_fiberwise ht]
    have hu := (Multiset.toFinset_card_le Q.roots).trans (card_roots' Q)
    rw [mul_comm]
    apply le_trans _ (Nat.mul_le_mul_right 2 hu)
    rw [← Finset.sum_const_nat (s:=Q.roots.toFinset) (f:=fun _ => 2) (m:=2) (by simp)]
    apply Finset.sum_le_sum
    intro x _
    exact Fibre.fibre_bound x (fun p hp => he p (mem_filter.mp hp).1)
      (fun p hp => hy p (mem_filter.mp hp).1) (fun p hp => (mem_filter.mp hp).2)
  unfold Q at hcard
  rw [natDegree_comp,natDegree_X_pow] at hcard
  have := hv.du
  unfold price at hc
  omega

def sqD (A : Frame) (G : Probe) :=
  G.U.comp (X^2) * (A.F.J^2-2*C A.F.d*C A.F.f*A.F.P^2) +
    C A.F.d^2*A.R^2*G.V.comp (X^2)

theorem parity_of_zero (hz : A.sqD G = 0)
    (hx : x ≠ 0) (hu : G.U.eval (x^2) ≠ 0) :
    (A.F.J.eval (-x)*A.F.P.eval x)^2 = (A.F.J.eval x*A.F.P.eval (-x))^2 := by
  have hall (z : ℂ) :
      (z^2)^A.r*G.U.eval (z^2)*(A.F.J.eval z)^2 +
        (A.F.P.eval z)^2*(A.F.d^2*G.V.eval (z^2) -
          2*A.F.d*A.F.f*(z^2)^A.r*G.U.eval (z^2)) = 0 := by
    have h := congrArg (eval z) hz
    simp only [sqD,eval_mul,eval_add,eval_sub,eval_C,eval_pow,eval_X,eval_comp,
      valP,eval_zero,eval_ofNat] at h
    rw [valP,← pow_mul,mul_comm 2,pow_mul]
    linear_combination (z^A.r)^2*h
  have hneg := hall (-x)
  rw [neg_sq] at hneg
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero A.r (pow_ne_zero 2 hx)) hu)
  linear_combination (A.F.P.eval x)^2*hneg-(A.F.P.eval (-x))^2*hall x

theorem sign_contradiction (hv : G.Valid A.R.natDegree)
    (he : ∀ p ∈ S, A.F.Holds p.1 p.2) (hx : ∀ p ∈ S, p.1 ≠ 0)
    (hy : ∀ p ∈ S, p.2 ≠ 0) (hc : 2*A.price < S.card)
    (hs : Free S Prod.fst Prod.snd A.F.Holds) (hz : A.sqD G = 0) :
    False := by
  obtain ⟨p,hp,hu⟩ := find_nonzero hv he hy hc
  have h₁ := he p hp
  have h₂ := Fibre.val_ne h₁ (hy p hp)
  have h₃ := parity_of_zero hz (hx p hp) hu
  have hneg (t : ℂ) (ht : Sign t) (hg : A.F.Holds (-p.1) (t*p.2)) : False := by
    have h := (hs p hp (-1) t (.inr rfl) ht (by simpa using hg)).1
    norm_num at h
  unfold Fibre.Holds at h₁
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h₃ with h|h
  · apply hneg 1 (.inl rfl)
    unfold Fibre.Holds
    apply mul_left_cancel₀ h₂
    linear_combination A.F.P.eval (-p.1)*h₁ - p.2*h
  apply hneg (-1) (.inr rfl)
  unfold Fibre.Holds
  apply mul_left_cancel₀ h₂
  linear_combination A.F.P.eval (-p.1)*h₁ + p.2*h

end Frame
end Directions.Biquad
