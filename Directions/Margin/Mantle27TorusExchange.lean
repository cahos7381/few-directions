module

public import Directions.Margin.Mantle27TorusMidpoint

/-!
# A simultaneous sign in a mixed row reduces one of the unmixed rows
-/

@[expose] public section
noncomputable section
open Finset Polynomial
open scoped Classical

namespace Directions.Biquad
open Directions.Torsion

namespace Dyadic.Quad

variable {Q : Quad} {S : Finset (ℂ × ℂ)} {h : ℕ} {x y z t u v g : ℂ}

variable {A B C D : Finset (ℂ × ℂ)}

theorem joint_excludes (r : Q.Row A h 1 v) (s : Q.Row B h u g)
    (hu : u^(4*h) ≠ 1) (hs : Q.Joint B) : ¬ Q.Joint A := by
  obtain ⟨p,hp,hp'⟩ := hs
  rintro ⟨q,hq,hq'⟩
  apply hu
  have he := joint_values (s.xn p hp) (r.xn q hq) (s.yn p hp) (r.yn q hq)
    (s.law p hp) hp' (r.law q hq) hq'
  rw [mul_comm 4 h,pow_mul,← s.xp p hp,show (4:ℕ)=2*2 by decide,pow_mul,
    pow_right_comm p.1 h 2]
  rcases he with he|he
  · rw [he,pow_right_comm q.1 2 h,r.xp q hq]
    simp
  rw [he,pow_right_comm q.1⁻¹ 2 h,inv_pow,r.xp q hq]
  simp

theorem exchange (a : Q.Row A h 1 1) (b : Q.Row B h 1 (g^2)) (c : Q.Row C h u g)
    (hu : u^(4*h) ≠ 1) (hj : Q.Joint C) : A.card ≤ 28 ∨ B.card ≤ 28 := by
  by_contra! hc
  obtain ⟨ha,hn⟩ := a.no_joint (joint_excludes a c hu hj) hc.1
  obtain ⟨hb,_⟩ := b.no_joint (joint_excludes b c hu hj) hc.2
  exact hn (joint_even c (midpoint (unit_ne c.ynorm) ha hb) hj)

theorem align_left (hg : g^(4*h) ≠ 1) (ha : Q.Aligned h 1) : ¬Q.Aligned h g := by
  intro hb
  apply hg
  unfold Aligned at ha hb
  rw [← pow_mul] at hb
  simpa only [one_pow,show 2*(2*h)=4*h by omega] using hb.symm.trans ha

theorem align_right (hn : g ≠ 0) (hg : g^(4*h) ≠ 1) (ha : Q.Aligned h g) :
    ¬Q.Aligned h (g^2) := by
  intro hb
  apply hg
  unfold Aligned at ha hb
  have he : g^(4*h) = (g^(4*h))^2 := by
    rw [← pow_mul,← pow_mul] at hb
    rw [← pow_mul] at ha
    rw [← pow_mul]
    simpa only [show 2*(2*h)=4*h by omega,show 2*(4*h)=4*h*2 by omega] using ha.symm.trans hb
  rw [sq] at he
  exact mul_left_cancel₀ (pow_ne_zero (4*h) hn) (he.symm.trans (mul_one _).symm)

theorem align_both (hg : g^(8*h) ≠ 1) (ha : Q.Aligned h 1) : ¬Q.Aligned h (g^2) := by
  apply align_left _ ha
  rwa [← pow_mul,show 2*(4*h)=8*h by omega]

end Dyadic.Quad

end Directions.Biquad
