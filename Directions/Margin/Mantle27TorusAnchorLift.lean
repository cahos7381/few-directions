module

public import Directions.Margin.Mantle27TorusRegular

/-!
# Constructing the quartic lift by additive transport
-/

@[expose] public section
noncomputable section
open Finset Polynomial
open scoped Classical

namespace Directions.Biquad
open Directions.Torsion

namespace Dyadic

variable {S : Finset (ℂ × ℂ)} {Q : ℂ[X]} {m : ℕ} {x y t : ℂ}

theorem moved_P {g : ℂ →+ ℂ} (hm : Odd m)
    (hg : g 1 = 1)
    (ht : ∀ x ∈ Directions.roots (2*m), ∀ c : ℂ, g (x*c) = x^(m+2)*g c)
    (hx : Sign (x^m)) (hy : Sign (y^m)) (he : P x * Q.eval y = y) :
    P (x^(m+2)) * (Probe.moved g Q).eval (y^(m+2)) = y^(m+2) := by
  have hh : 0 < 2*m := by have := hm.pos; omega
  have hx' : x ∈ Directions.roots (2*m) := by
    rw [Directions.mem_roots hh,mul_comm 2 m,pow_mul,Frame.sq_sign hx]
  have hy' : y ∈ Directions.roots (2*m) := by
    rw [Directions.mem_roots hh,mul_comm 2 m,pow_mul,Frame.sq_sign hy]
  have hi : x⁻¹ ∈ Directions.roots (2*m) := by
    rw [Directions.mem_roots hh,inv_pow,(Directions.mem_roots hh).mp hx',inv_one]
  have hym : g y = y^(m+2) := by simpa only [mul_one,hg] using ht y hy' 1
  have hl := congrArg g he
  rw [show P x*Q.eval y = x*Q.eval y-(Q.eval y+Q.eval y)+x⁻¹*Q.eval y by unfold P;ring,
    map_add,map_sub,map_add,ht x hx',ht _ hi,inv_pow,hym] at hl
  rw [Probe.move_eval hh hy' ht,P]
  linear_combination hl

def movedQ (g : ℂ →+ ℂ) (Q : ℂ[X]) (t : ℂ) :=
  C t*(Probe.moved g Q).comp (C t*X^2)

theorem movedQ_degree {g : ℂ →+ ℂ} (ht : t ≠ 0) (hd : Q.natDegree ≤ 2) :
    (movedQ g Q t).natDegree ≤ 4 := by
  have h := Probe.moved_degree g Q
  rw [movedQ,natDegree_C_mul ht,natDegree_comp,natDegree_C_mul ht,natDegree_X_pow]
  omega

theorem movedQ_rel {g : ℂ →+ ℂ} (hm : Odd m)
    (hg : g 1 = 1)
    (htr : ∀ x ∈ Directions.roots (2*m), ∀ c : ℂ, g (x*c) = x^(m+2)*g c)
    (hx : Sign (x^m)) (ht : Sign t) (hy : y^m = t) (he : P x * Q.eval y = y) :
    P (x^(m+2)) * (movedQ g Q t).eval y = y^2 := by
  have h := moved_P hm hg htr hx (show Sign (y^m) by rw [hy];exact ht) he
  rw [pow_add y,hy] at h
  rw [movedQ,eval_mul,eval_C,eval_comp,eval_mul,eval_C,eval_pow,eval_X,mul_left_comm,h,
    ← mul_assoc,← sq,Frame.sq_sign ht,one_mul]

theorem anchor_lift (h : Slice S m t)
    (hd : Q.natDegree ≤ 2) (he : ∀ p ∈ S, P p.1 * Q.eval p.2 = p.2) :
    Nonempty (Lift S m O) := by
  have hm := h.odd
  have hc : (m+2).Coprime (2*m) := by
    apply Nat.Coprime.mul_right
    · rw [Nat.coprime_add_self_left,Nat.coprime_two_right]
      exact hm
    rw [Nat.coprime_self_add_left,Nat.coprime_two_left]
    exact hm
  obtain ⟨g,hg,ht⟩ := transport (by have := hm.pos;omega) hc (one_ne_zero : (1:ℂ) ≠ 0)
  refine ⟨⟨P,fun x => P (x^(m+2)),Q,movedQ g Q t,hd,movedQ_degree h.sign.ne hd,
    le_rfl,half_not_mem,he,?_,?_,?_,?_,?_⟩⟩
  · exact fun p hp => movedQ_rel hm hg ht (h.left p hp) h.sign (h.right p hp) (he p hp)
  · exact fun p hp => P_integral hm (h.left p hp)
  · exact fun p hp => P_next hm (h.left p hp)
      (left_ne_zero_of_mul ((he p hp).trans_ne (h.ym hp).2.2))
  · intro p hp q hq _ h₁ h₂
    have hxp := of_not_not (mt (P_good hm (h.left p hp)) h₁)
    have hxq := of_not_not (mt (P_good hm (h.left q hq)) h₂)
    have hv (p) (hp : p ∈ S) (h' : p.1^2 = 1) : p.1 = -1 := by
      apply (sq_eq_one_iff.mp h').resolve_left
      intro hn
      have hne := left_ne_zero_of_mul ((he p hp).trans_ne (h.ym hp).2.2)
      exact hne (by rw [hn];norm_num [P])
    exact (hv p hp hxp).trans (hv q hq hxq).symm
  exact fun p hp => P_congr hm (h.left p hp)

end Dyadic

end Directions.Biquad
