module

public import Directions.Margin.Mantle27TorusCommon

/-!
# Solutions in a pair of specified cosets
-/

@[expose] public section
noncomputable section
open Finset Polynomial
open scoped Classical

namespace Directions.Biquad
open Directions.Torsion

namespace Dyadic.Quad

variable {Q : Quad} {S : Finset (ℂ × ℂ)} {h : ℕ} {x y z t u v g : ℂ}

structure Row (Q : Quad) (S : Finset (ℂ × ℂ)) (h : ℕ) (u v : ℂ) : Prop where
  pos : 0 < h
  xnorm : ‖u‖=1
  ynorm : ‖v‖=1
  xp : ∀ p ∈ S, p.1^h=u^h
  yp : ∀ p ∈ S, p.2^h=v^h
  law : ∀ p ∈ S, Q.Holds p.1 p.2

namespace Row

variable (r : Q.Row S h u v)

include r

theorem scales : Scaled S Prod.fst Prod.snd h u⁻¹ v⁻¹ := by
  intro p hp
  rw [Directions.mem_roots r.pos,Directions.mem_roots r.pos,mul_pow,mul_pow,r.xp p hp,r.yp p hp,
    inv_pow,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ (unit_ne r.xnorm)),
    inv_mul_cancel₀ (pow_ne_zero _ (unit_ne r.ynorm))]
  exact ⟨rfl,rfl⟩

theorem arcs : Arcs S Prod.fst Prod.snd h := by
  refine ⟨?_,?_,u⁻¹,v⁻¹,inv_ne_zero (unit_ne r.xnorm),inv_ne_zero (unit_ne r.ynorm),r.scales⟩
  · intro p hp
    simpa [norm_mul,r.xnorm] using roots_unit r.pos (r.scales p hp).1
  intro p hp
  simpa [norm_mul,r.ynorm] using roots_unit r.pos (r.scales p hp).2

theorem xn (p) (hp : p ∈ S) : p.1 ≠ 0 := unit_ne (r.arcs.left p hp)
theorem yn (p) (hp : p ∈ S) : p.2 ≠ 0 := unit_ne (r.arcs.right p hp)

theorem small : S.card ≤ 36 := by
  exact torsion_twin_arcs_36 r.pos Q.hd Q.hf (by norm_num : (-1:ℂ) ≠ 0) r.arcs
    (fun p hp => (Q.rect (r.xn p hp)).mp (r.law p hp))

theorem y_unique (hn : ¬ Q.Aligned h v) (p) (hp : p ∈ S) (ht : t^(2*h)=v^(2*h))
    (he : Q.Holds p.1 t) : p.2=t := by
  by_contra heq
  apply hn
  unfold Aligned
  rw [y_product (r.yn p hp) heq (r.law p hp) he,mul_pow,ht,sq v,mul_pow,
    pow_mul,pow_right_comm p.2 2 h,r.yp p hp,← pow_mul,mul_comm h 2]

theorem no_axis (hn : ¬ Q.Aligned h v) (p) (hp : p ∈ S) : ¬ Q.Holds p.1 (-p.2) := by
  intro he
  have ht : (-p.2)^(2*h)=v^(2*h) := by
    rw [pow_mul,neg_sq,pow_right_comm,r.yp p hp,pow_right_comm _ h 2,← pow_mul]
  exact r.yn p hp (neg_eq_self.mp (r.y_unique hn p hp ht he).symm)

theorem x_inj (hn : ¬ Q.Aligned h v) : Set.InjOn Prod.fst (S : Set (ℂ × ℂ)) := by
  intro p hp q hq he
  have ht : q.2^(2*h)=v^(2*h) := by rw [mul_comm 2 h,pow_mul,r.yp q hq,pow_mul]
  exact Prod.ext he (r.y_unique hn p hp ht (by rw [he];exact r.law q hq))

end Row

end Dyadic.Quad

end Directions.Biquad
