module

public import Directions.Margin.Mantle27TorusTwoTests
public import Addenda.Angles.Ten28Main

/-!
# Each of the two same-polygon parts
-/

@[expose] public section
noncomputable section
open Finset Polynomial
open scoped Classical ComplexConjugate

namespace Directions.Rim28

open Biquad Biquad.Dyadic Biquad.Dyadic.Quad Directions.Torsion

variable {h : ℕ} {S T : Finset (ℂ × ℂ)} {Q : Quad}
  {a b c d e f D t y z : ℂ}


structure Side (Q : Quad) (S : Finset (ℂ × ℂ)) (h : ℕ) (t : ℂ) : Prop where
  odd : Odd h
  sign : Sign t
  first : ∀ p ∈ S, p.1^h = 1
  second : ∀ p ∈ S, p.2^h = t
  holds : ∀ p ∈ S, Q.Holds p.1 p.2

namespace Side

variable (s : Side Q S h t)
include s

theorem xn (p) (hp : p ∈ S) : p.1 ≠ 0 := Ten28.root_ne s.odd (s.first p hp)

theorem span : S.card ≤ (S.image Prod.snd).card*2 := Q.y_pair s.xn s.holds

theorem ten : S.card ≤ 10 := by
  let g (p : ℂ × ℂ) := (p.1,t*p.2)
  have hi : Function.Injective g := by
    intro p q he
    obtain ⟨hx,hy⟩ := Prod.mk.inj he
    exact Prod.ext hx (mul_left_cancel₀ s.sign.ne hy)
  let U := Q.shift t s.sign.ne
  rw [←card_image_of_injective S hi]
  apply Ten28.ten s.odd U.hd U.hf (by norm_num : (-1:ℂ) ≠ 0) (e := U.e)
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    exact s.first q hq
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    change (t*q.2)^h = 1
    rw [mul_pow,s.second q hq]
    rcases s.sign with he|he
    · simp [he]
    rw [he,s.odd.neg_one_pow]
    norm_num
  intro p hp
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
  exact (U.rect (s.xn q hq)).mp ((Q.shift_iff s.sign.ne).mpr (s.holds q hq))

theorem integral (hn : 4 < S.card) : Q.Integral := by
  intro z hz
  have hs := s.span
  apply nodes s.odd s.sign s.second (by rw [Q.poly_degree]; omega) _ hz
  intro p hp
  have ha := s.first p hp
  have hu := (signed_mem s.odd.pos (s.second p hp) s.sign).1
  have hc := left_ne_zero_of_mul ((s.holds p hp).trans_ne
    (signed_mem s.odd.pos (s.second p hp) s.sign).2.2)
  have hx : p.1^2 ≠ 1 := by
    intro he
    rcases sq_eq_one_iff.mp he with h|h
    · exact hc (by norm_num [P,h])
    rw [h,s.odd.neg_one_pow] at ha
    norm_num at ha
  have hr := O.mul_mem (P_good s.odd (.inl ha) hx) hu
  rwa [←show P p.1 * Q.poly.eval p.2 = p.2 from s.holds p hp,inv_mul_cancel_left₀ hc] at hr

end Side

end Directions.Rim28
