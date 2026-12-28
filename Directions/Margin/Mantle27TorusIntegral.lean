module

public import Directions.Margin.Mantle27TorusTerminal

/-!
# Transferring integrality to every possible ordinate
-/

@[expose] public section
noncomputable section
open Finset Polynomial
open scoped Classical

namespace Directions.Biquad
open Directions.Torsion

namespace Dyadic

variable {m : ℕ} {x y t : ℂ} {S : Finset (ℂ × ℂ)}

theorem nodes (hm : Odd m) (ht : Sign t)
    (hy : ∀ p ∈ S, p.2^m = t)
    {L : ℂ[X]} (hL : L.natDegree < (S.image Prod.snd).card)
    (he : ∀ p ∈ S, L.eval p.2 ∈ O) {z : ℂ} (hz : z ∈ O) :
    L.eval z ∈ O := by
  apply interpolation (S:=S.image Prod.snd) _ _ _ hL hz
  · intro y hy'
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hy'
    exact (signed_mem hm.pos (hy p hp) ht).1
  · intro y hy' x hx' hne
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hy'
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hx'
    exact separated hm ht (hy p hp) (hy q hq) hne
  intro y hy'
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hy'
  exact he p hp

namespace Quad

variable (Q : Quad)

theorem slice (hm : Odd m) (ht : Sign t)
    (hx : ∀ p ∈ S, Sign (p.1^m)) (hy : ∀ p ∈ S, p.2^m = t)
    (he : ∀ p ∈ S, Q.Holds p.1 p.2) : Slice S m t := by
  have h₀ : (-1:ℂ) ≠ 0 := by norm_num
  exact rectangular_slice hm ht h₀ h₀ Q.hd Q.hf h₀ (.inl (by norm_num)) hx hy
    (fun p h => (Q.rect (signed_mem hm.pos rfl (hx p h)).2.2).mp (he p h))

theorem slice_integral (h : Slice S m t)
    (he : ∀ p ∈ S, Q.Holds p.1 p.2)
    (hc : 8 < S.card) {z : ℂ} (hz : z ∈ O) : Q.poly.eval z ∈ O := by
  let T := S.filter (fun p => p.1^2 ≠ 1)
  let U := S.filter (fun p => ¬ p.1^2 ≠ 1)
  have hu : U.card ≤ 2 := by
    apply h.vertical U (filter_subset ..) (-1)
    intro p hp
    obtain ⟨hp',h₁⟩ := mem_filter.mp hp
    apply (sq_eq_one_iff.mp (of_not_not h₁)).resolve_left
    intro hh
    have hn := left_ne_zero_of_mul ((he p hp').trans_ne (h.ym hp').2.2)
    exact hn (by rw [hh];norm_num [P])
  have hcard : T.card+U.card=S.card :=
    card_filter_add_card_filter_not (s:=S) (fun p => p.1^2 ≠ 1)
  have hh := h.horizontal T (filter_subset ..)
  apply nodes h.odd h.sign (fun p hp => h.right p (mem_filter.mp hp).1)
    (S:=T) (by rw [Q.poly_degree];omega) _ hz
  intro p hp
  obtain ⟨hp',hh⟩ := mem_filter.mp hp
  have ht := P_good h.odd (h.left p hp') hh
  have hy := h.ym hp'
  have hn := left_ne_zero_of_mul ((he p hp').trans_ne hy.2.2)
  have hu := O.mul_mem ht hy.1
  rwa [← show P p.1*Q.poly.eval p.2=p.2 from he p hp',inv_mul_cancel_left₀ hn] at hu


theorem all_integral (hm : Odd m)
    (hx : ∀ p ∈ S, p.1 ∈ Directions.roots (2*m))
    (hy : ∀ p ∈ S, p.2 ∈ Directions.roots (2*m))
    (he : ∀ p ∈ S, Q.Holds p.1 p.2)
    (hc : 16 < S.card) {z : ℂ} (hz : z ∈ O) : Q.poly.eval z ∈ O := by
  obtain ⟨t,ht,T,hT,hb,hs⟩ := larger (T:=S) (fun p => p.2^m)
    (fun p hp => Polar.half_sign hm.pos (hy p hp))
  have hh := Q.slice hm ht (fun p hp => Polar.half_sign hm.pos (hx p (hT hp)))
    hs (fun p hp => he p (hT hp))
  exact Q.slice_integral hh (fun p hp => he p (hT hp)) (by omega) hz

def Integral : Prop := ∀ z ∈ O, Q.poly.eval z ∈ O

theorem not_quarter (hi : Q.Integral)
    (hy : y ≠ 0) (hym : y ∈ O) (hy' : y⁻¹ ∈ O)
    (he : Q.Holds x y) : x^2 ≠ -1 := by
  intro h
  have hn : x ≠ 0 := by intro h₀;norm_num [h₀] at h
  have hp : P x = -2 := by
    apply mul_left_cancel₀ hn
    rw [P_times hn]
    linear_combination h
  have hh : (2:ℂ)⁻¹ = -(Q.poly.eval y * y⁻¹) := by
    unfold Holds at he
    rw [hp] at he
    field_simp
    linear_combination -he
  exact half_not_mem (by rw [hh];exact O.neg_mem (O.mul_mem (hi y hym) hy'))

theorem axis_unit (hy : y ≠ 0) (he : Q.Holds x y) (he' : Q.Holds x (-y)) :
    P x * Q.e = 1 := by
  unfold Holds at he he'
  rw [poly_eval] at he he'
  apply mul_right_cancel₀ hy
  linear_combination he/2-he'/2

theorem both_even (hi : Q.Integral)
    (hy : y ≠ 0) (hym : y ∈ O) (hy' : y⁻¹ ∈ O)
    (he : Q.Holds x y) (he' : Q.Holds (-x) (-y)) :
    Q.e/2 ∈ O := by
  have heq : Q.e/2 = Q.poly.eval y*Q.poly.eval (-y)*(y⁻¹)^2 := by
    unfold Holds at he he'
    rw [show P (-x) = -P x-4 by simp only [P,inv_neg];ring] at he'
    have hl : Q.poly.eval y-Q.poly.eval (-y)=2*Q.e*y := by rw [poly_eval,poly_eval];ring
    field_simp
    linear_combination (Q.poly.eval (-y)*he+Q.poly.eval y*he'-y*hl)/2
  rw [heq]
  exact O.mul_mem (O.mul_mem (hi y hym) (hi _ (O.neg_mem hym))) (O.pow_mem hy' _)

end Quad
end Dyadic

end Directions.Biquad
