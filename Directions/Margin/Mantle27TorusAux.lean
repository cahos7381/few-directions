module

public import Directions.Margin.Mantle27TorusSharp

/-!
# Positive first-sign comparisons share a single transported quadratic
-/

@[expose] public section
noncomputable section
open Finset Polynomial
open scoped Classical

namespace Directions.Biquad
open Directions.Torsion

namespace Dyadic.Quad
variable (Q : Quad) {m : ℕ} {s t u v x y : ℂ} {S : Finset (ℂ × ℂ)}

def aux (g : ℂ →+ ℂ) (hv : v ≠ 0) (t : ℂ) :=
  C (t*v⁻¹)*(Probe.moved g (Q.shift v hv).poly).comp (C (t*v)*X)

theorem aux_degree (g : ℂ →+ ℂ) (hv : v ≠ 0) (ht : Sign t) :
    (Q.aux g hv t).natDegree ≤ 2 := by
  have hh := Probe.moved_degree g (Q.shift v hv).poly
  rw [poly_degree] at hh
  rw [aux,natDegree_C_mul (mul_ne_zero ht.ne (inv_ne_zero hv)),
    natDegree_comp,natDegree_C_mul (mul_ne_zero ht.ne hv),natDegree_X,mul_one]
  exact hh

theorem aux_eval (g : ℂ →+ ℂ) (hv : v ≠ 0) (t y : ℂ) :
    (Q.aux g hv t).eval y =
      t*v⁻¹*(Probe.moved g (Q.shift v hv).poly).eval (t*(v*y)) := by
  simp only [aux,eval_mul,eval_C,eval_comp,eval_X,mul_assoc]

theorem aux_eq {g : ℂ →+ ℂ} {hv : v ≠ 0} (ht : Sign t) (hu : Sign u)
    (h : Q.aux g hv t = Q.poly) (y : ℂ) :
    Q.poly.eval (t*u*y) = t*u*(Q.aux g hv u).eval y := by
  rw [← h,Q.aux_eval,Q.aux_eval]
  rw [show t*(v*(t*u*y)) = u*(v*y) by
    linear_combination v*u*y*(Frame.sq_sign ht)]
  linear_combination -(t*v⁻¹*(Probe.moved g (Q.shift v hv).poly).eval (u*(v*y)))*
    Frame.sq_sign hu

theorem auxiliaries (hm : 0 < m) (hm' : Even m) (hv : v ≠ 0)
    (hs : Scaled S Prod.fst Prod.snd (2*m) 1 v)
    (he : ∀ p ∈ S, Q.Holds p.1 p.2) :
    ∃ g : ℂ →+ ℂ, ∀ p ∈ S,
      P (p.1^m*p.1) * (Q.aux g hv ((v*p.2)^m)).eval p.2 = p.2 := by
  have hh : 0 < 2*m := by omega
  have hc : (m+1).Coprime (2*m) := by
    apply Nat.Coprime.mul_right
    · rw [Nat.coprime_two_right,Nat.odd_iff]
      rw [Nat.even_iff] at hm'
      omega
    rw [Nat.coprime_self_add_left]
    exact Nat.coprime_one_left _
  obtain ⟨g,hg,ht⟩ := transport hh hc (one_ne_zero : (1:ℂ) ≠ 0)
  refine ⟨g,?_⟩
  intro p hp
  have hx := (hs p hp).1
  rw [one_mul] at hx
  have hy := (hs p hp).2
  have moved (x y : ℂ) (hx' : x ∈ Directions.roots (2*m))
      (hy' : y ∈ Directions.roots (2*m)) (L : ℂ[X]) (he : P x*L.eval y=y) :
      P (x^(m+1)) * (Probe.moved g L).eval (y^(m+1)) = y^(m+1) := by
    have hi : x⁻¹ ∈ Directions.roots (2*m) := by
      rw [Directions.mem_roots hh,inv_pow,(Directions.mem_roots hh).mp hx',inv_one]
    have hym : g y = y^(m+1) := by simpa only [mul_one,hg] using ht y hy' 1
    have hl := congrArg g he
    rw [show P x*L.eval y = x*L.eval y-(L.eval y+L.eval y)+x⁻¹*L.eval y by unfold P;ring,
      map_add,map_sub,map_add,ht x hx',ht _ hi,inv_pow,hym] at hl
    rw [Probe.move_eval hh hy' ht,P]
    linear_combination hl
  have h := moved _ _ hx hy (Q.shift v hv).poly ((Q.shift_iff hv).mpr (he p hp))
  rw [pow_succ,pow_succ (v*p.2)] at h
  rw [Q.aux_eval,mul_left_comm,h]
  have ht' := Frame.sq_sign (Polar.half_sign hm hy)
  calc
    _ = ((v*p.2)^m)^2 * (v⁻¹*v)*p.2 := by ring
    _ = p.2 := by rw [ht',inv_mul_cancel₀ hv,one_mul,one_mul]

end Dyadic.Quad

end Directions.Biquad
