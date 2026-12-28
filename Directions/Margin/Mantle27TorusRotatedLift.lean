module

public import Directions.Margin.Mantle27TorusWeight

/-!
# The quartic lift for a rotated first coordinate
-/

@[expose] public section
noncomputable section
open Finset Polynomial
open scoped Classical

namespace Directions.Biquad
open Directions.Torsion

namespace Dyadic

variable {S : Finset (ℂ × ℂ)} {Q : ℂ[X]} {m : ℕ} {a b x y t : ℂ}

theorem cycl_signed (hx : Sign (x^m)) : x ∈ cycl m :=
  Subring.subset_closure (show x^(2*m)=1 by rw [mul_comm 2 m,pow_mul,Frame.sq_sign hx])

theorem weight_rel (hx : x ≠ 0) (he : (a*x-b)^2 * Q.eval y = x*y) :
    weight a b x * Q.eval y = y := by
  unfold weight
  rw [mul_comm _ x⁻¹,mul_assoc,he,inv_mul_cancel_left₀ hx]

theorem weight_moved (F : Frobenius m) (ha : a ∈ cycl m) (hb : b ∈ cycl m)
    (hx : Sign (x^m)) (ht : Sign t) (hy : y^m = t)
    (he : (a*x-b)^2 * Q.eval y = x*y) :
    weight (F.φ a) (F.φ b) (x^(m+2)) * (movedQ F.φ Q t).eval y = y^2 := by
  have hx' : x^(2*m)=1 := by rw [mul_comm 2 m,pow_mul,Frame.sq_sign hx]
  have hy' : y^(2*m)=1 := by rw [mul_comm 2 m,pow_mul,hy,Frame.sq_sign ht]
  have hn := (signed_mem F.odd.pos rfl hx).2.2
  have hc := cycl_signed hx
  have hu := (cycl m).sub_mem ((cycl m).mul_mem ha hc) hb
  have hh := congrArg F.φ he
  rw [F.scales ((cycl m).pow_mem hu 2),F.scales hc,
    show F.φ ((a*x-b)^2) = (F.φ a*x^(m+2)-F.φ b)^2 by
      rw [sq,F.scales hu,map_sub,F.scales ha,F.on_root hx',sq],
    F.on_root hx',F.on_root hy',
    ← Probe.move_eval F.period_pos ((Directions.mem_roots F.period_pos).mpr hy') F.root] at hh
  have hk := weight_rel (pow_ne_zero (m+2) hn) hh
  rw [pow_add y m,hy] at hk
  rw [movedQ,eval_mul,eval_C,eval_comp,eval_mul,eval_C,eval_pow,eval_X,mul_left_comm,hk,
    ← mul_assoc,← sq,Frame.sq_sign ht,one_mul]

theorem weight_lift (F : Frobenius m) (M : Place) (h : Slice S m t)
    (ha : a ∈ cycl m) (hb : b ∈ cycl m) (hn : ¬M.small a ∨ ¬M.small b)
    (hd : Q.natDegree ≤ 2) (he : ∀ p ∈ S, (a*p.1-b)^2 * Q.eval p.2 = p.1*p.2) :
    Nonempty (Lift S m M.localRing) := by
  have h₁ (p) (hp : p ∈ S) := signed_mem h.odd.pos rfl (h.left p hp)
  have hr (p) (hp : p ∈ S) := weight_rel (h₁ p hp).2.2 (he p hp)
  have hp' (p) (hp : p ∈ S) :=
    weight_mem (cycl_le h.odd ha) (cycl_le h.odd hb) (h₁ p hp).1 (h₁ p hp).2.1
  refine ⟨⟨weight a b,fun x => weight (F.φ a) (F.φ b) (x^(m+2)),Q,movedQ F.φ Q t,hd,
    movedQ_degree h.sign.ne hd,M.extends_O,M.half_absent,hr,?_,?_,?_,?_,?_⟩⟩
  · exact fun p hp => weight_moved F ha hb (h.left p hp) h.sign (h.right p hp) (he p hp)
  · exact fun p hp => M.extends_O (hp' p hp)
  · intro p hp
    exact M.good_next (h.left p hp) (hp' p hp) (weight_next ha hb (h.left p hp))
      (left_ne_zero_of_mul ((hr p hp).trans_ne (h.ym hp).2.2))
      (weight_congr F ha hb (h.left p hp))
  · exact fun p hp _ _ => M.unique_bad h.odd (cycl_le h.odd ha)
      (cycl_le h.odd hb) hn (h.left p hp)
  exact fun p hp => M.extends_O (weight_congr F ha hb (h.left p hp))

end Dyadic

end Directions.Biquad
