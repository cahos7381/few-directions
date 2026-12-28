module

public import Directions.Margin.Mantle27TorusCoincidences

/-!
# A rotated row over a non-torsion first phase
-/

@[expose] public section
noncomputable section
open Finset Polynomial
open scoped Classical

namespace Directions.Biquad
open Directions.Torsion

namespace Dyadic.Quad

variable {Q : Quad} {S : Finset (ℂ × ℂ)} {h : ℕ} {x y z t u v g : ℂ}

namespace Row

variable (r : Q.Row S h u v)
include r

theorem quarter (hu : u^(4*h) ≠ 1) (p) (hp : p ∈ S) : p.1^2 ≠ -1 := by
  intro he
  apply hu
  rw [mul_comm 4 h,pow_mul,← r.xp p hp,← pow_mul,mul_comm h 4,pow_mul,
    show (4:ℕ)=2*2 by decide,pow_mul,he,neg_one_sq,one_pow]

theorem clean (hu : u^(4*h) ≠ 1) : (Q.cleanSet S).card ≤ 32 := by
  have hm : (-1:ℂ) ≠ 0 := by norm_num
  obtain ⟨A,ha,hp,_,_,_,heq⟩ := rectangle_data hm hm Q.hd Q.hf hm
    (show (2:ℂ) ≠ 0 ∨ Q.e ≠ 0 from .inl (by norm_num))
  have hs : Q.cleanSet S ⊆ S := sdiff_subset
  apply Frame.free32 r.pos ha hp Q.hd Q.hf hm heq _ _
    (inv_ne_zero (unit_ne r.xnorm)) (inv_ne_zero (unit_ne r.ynorm))
    (fun p h => r.scales p (hs h))
  · intro p h
    exact (heq _ _).mpr ((Q.rect (r.xn p (hs h))).mp (r.law p (hs h)))
  intro p h s t hs' ht hh
  rcases ht with rfl|rfl
  · rw [one_mul] at hh
    rcases hs' with rfl|rfl
    · exact ⟨rfl,rfl⟩
    rw [neg_one_mul] at hh
    have hx := r.xn p (hs h)
    have hv := flip_axis hm hm hx (r.yn p (hs h)) ((Q.rect hx).mp (r.law p (hs h)))
      ((heq _ _).mp hh)
    exact False.elim (r.quarter hu p (hs h) (by simpa using hv))
  rw [neg_one_mul] at hh
  exact False.elim (Q.clean_strong S p h s hs'
    ((Q.rect (mul_ne_zero hs'.ne (r.xn p (hs h)))).mpr ((heq _ _).mp hh)))

theorem cross_bound (hu : u^(4*h) ≠ 1) :
    S.card ≤ 36 ∧ (¬ Q.Aligned h v → S.card ≤ 34) ∧ (¬ Q.Joint S → S.card ≤ 34) ∧
      (¬ Q.Aligned h v → ¬ Q.Joint S → S.card ≤ 32) := by
  have hp := Q.clean_price S
  have hc := r.clean hu
  refine ⟨r.small,?_,?_,?_⟩
  · intro hn
    rw [r.empty_axis hn,card_empty] at hp
    have := r.small_both hu hn
    omega
  · intro hn
    rw [empty_both hn,card_empty] at hp
    have := r.small_axis hu
    omega
  intro ha hj
  rw [r.empty_axis ha,empty_both hj,card_empty] at hp
  omega

end Row

end Dyadic.Quad

end Directions.Biquad
