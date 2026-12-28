module

public import Directions.Margin.Mantle27TorusQuad

/-!
# The two positive first-sign tests cost only four each
-/

@[expose] public section
noncomputable section
open Finset Polynomial
open scoped Classical

namespace Directions.Biquad
open Directions.Torsion

namespace Dyadic.Quad

variable (Q : Quad) {S : Finset (ℂ × ℂ)} {U : ℂ[X]}

theorem y_zero (hx : ∀ p ∈ S, p.1 ≠ 0) (he : ∀ p ∈ S, Q.Holds p.1 p.2)
    (hu : ∀ p ∈ S, U.eval p.2 = 0) (hc : U.natDegree*2 < S.card) :
    U = 0 := by
  by_contra hn
  have hcard := Q.y_pair hx he
  have hh : (S.image Prod.snd).card ≤ U.natDegree := by
    apply few_zeros (x:=id) U hn (fun _ _ _ _ h => h)
    intro y hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
    exact hu p hp
  omega

theorem positive_test (hd : U.natDegree ≤ 2)
    (hx : ∀ p ∈ S, p.1 ≠ 0) (hy : ∀ p ∈ S, p.2 ≠ 0)
    (he : ∀ p ∈ S, Q.Holds p.1 p.2)
    (hu : ∀ p ∈ S, P p.1 * U.eval p.2 = p.2)
    (hc : 4 < S.card) : U = Q.poly := by
  apply sub_eq_zero.mp
  apply Q.y_zero hx he
  · intro p hp
    have hn := left_ne_zero_of_mul ((hu p hp).trans_ne (hy p hp))
    rw [eval_sub]
    apply mul_left_cancel₀ hn
    rw [mul_sub,hu p hp,show P p.1*Q.poly.eval p.2=p.2 from he p hp,sub_self,mul_zero]
  have hh := natDegree_sub_le U Q.poly
  rw [Q.poly_degree] at hh
  omega

theorem negative_test (hd : U.natDegree ≤ 2)
    (hx : ∀ p ∈ S, p.1 ≠ 0) (he : ∀ p ∈ S, Q.Holds p.1 p.2)
    (hu : ∀ p ∈ S, P (-p.1) * U.eval p.2 = p.2) :
    S.card ≤ 8 := by
  by_contra! hc
  let B := X+C 4*Q.poly
  have hb : B = C (4*Q.d)*X^2+C (1+4*Q.e)*X+C (4*Q.f) := by
    simp only [B,poly,map_add,map_one,map_mul]
    ring
  have hb' : B.natDegree = 2 := by
    rw [hb]
    exact natDegree_quadratic (mul_ne_zero (by norm_num) Q.hd)
  have hz : B*U+X*Q.poly = 0 := by
    apply Q.y_zero hx he
    · intro p hp
      have hl := hu p hp
      have hr := he p hp
      unfold Holds at hr
      rw [show P (-p.1) = -P p.1-4 by simp only [P,inv_neg];ring] at hl
      simp only [B,eval_add,eval_mul,eval_C,eval_X]
      linear_combination -Q.poly.eval p.2*hl-U.eval p.2*hr
    have hh := Q.poly_degree
    have hv : (B*U+X*Q.poly).natDegree ≤ 4 := by compute_degree;omega
    omega
  have ht : IsCoprime B X := by
    rw [hb]
    exact (cop_X (mul_ne_zero (by norm_num) Q.hf)).symm
  have hv : B ∣ Q.poly := by
    apply ht.dvd_of_dvd_mul_left
    refine ⟨-U,?_⟩
    linear_combination hz
  have hX : B ∣ X := by
    have := dvd_sub (dvd_refl B) (dvd_mul_of_dvd_right hv (C 4))
    rwa [show B-C 4*Q.poly=X by unfold B;ring] at this
  have ht' := natDegree_le_of_dvd hX X_ne_zero
  rw [hb',natDegree_X] at ht'
  omega

end Dyadic.Quad

end Directions.Biquad
