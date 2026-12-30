module

public import Addenda.Counting.SpectrumGap

/-!
# Orthogonal residual of a scalar function modulo affine functions
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Spectrum

open scoped Classical
open Gauge Scale
variable {ι : Type} {S A B : Finset ι} {x y z u v : ι → ℂ} {i j k l : ι}
  {a b c d t : ℂ} {D E : Finset ℂ} {n m r : ℕ}
variable {f g : ℂ → ℂ} {w : ι → ℂ}

def frame (S : Finset ι) (x y u v : ι → ℂ) :=
  Ortho S u v ∧ ∃ a b t : ℂ, a ≠ 0 ∧ b ≠ 0 ∧
    (∀ i, u i = a*centered S x i) ∧ (∀ i, v i = b*Gauge.residual S x y t i)

theorem make_frame (h : spans S x y) : ∃ u v, frame S x y u v := by
  obtain ⟨t,ht⟩ := h.orthogonal
  obtain ⟨a,ha,hu⟩ := make_unit h.center_power
  obtain ⟨b,hb,hv⟩ := make_unit (h.residual_power t)
  let u i := a*centered S x i
  let v i := b*Gauge.residual S x y t i
  have hs := h.nonempty
  refine ⟨u,v,⟨hu,hv,?_,?_,?_⟩,a,b,t,ha,hb,fun _ => rfl,fun _ => rfl⟩
  · simp only [u,← mul_sum,centered_sum hs,mul_zero]
  · simp only [v,Gauge.residual,← mul_sum,sum_sub_distrib,centered_sum hs,mul_zero,sub_self]
  · have hg : gram S v u = b*gram S (Gauge.residual S x y t) (centered S x)*conj a := by
      unfold gram u v
      rw [mul_sum,sum_mul]
      apply sum_congr rfl
      intro i _
      rw [map_mul]
      ring
    rw [hg,ht,mul_zero,zero_mul]

theorem frame.transforms (h : frame S x y u v) :
    ∀ d : ℂ, ∃ a, ∀ i j, along x y d i j → along u v a i j := by
  obtain ⟨_,a,b,t,ha,_,hu,hv⟩ := h
  intro d
  refine ⟨b*(d-t)/a,?_⟩
  intro i j he
  unfold along at he ⊢
  rw [hu,hu,hv,hv]
  unfold Gauge.residual centered
  field_simp
  linear_combination he

theorem gram_swap (h : gram S u v = 0) : gram S v u = 0 := by
  have he : gram S v u = conj (gram S u v) := by
    simp only [gram,map_sum,map_mul,starRingEnd_self_apply]
    exact sum_congr rfl fun i _ => mul_comm _ _
  rw [he,h,map_zero]

def tail (S : Finset ι) (u v z : ι → ℂ) (i : ι) :=
  centered S z i - gram S (centered S z) u*u i - gram S (centered S z) v*v i

theorem residual_zero (h : Ortho S u v) (hs : S.Nonempty) (z : ι → ℂ) :
    (∑ i∈S, tail S u v z i) = 0 ∧ gram S (tail S u v z) u = 0 ∧
      gram S (tail S u v z) v = 0 := by
  unfold tail
  refine ⟨?_,?_,?_⟩
  · rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,← mul_sum,h.su,h.sv,centered_sum hs]
    ring
  · rw [gram_sub,gram_sub,gram_const,gram_const,h.zero,gram_self,h.left]
    simp
  rw [gram_sub,gram_sub,gram_const,gram_const,gram_swap h.zero,gram_self,h.right]
  simp

def off (x y z : ι → ℂ) (a b c : ℂ) (i : ι) := z i - linear x y a b c i

theorem frame.affine_tail (h : frame S x y u v) (z : ι → ℂ) :
    ∃ a b c, tail S u v z = off x y z a b c := by
  obtain ⟨_,p,q,t,_,_,hu,hv⟩ := h
  let a := gram S (centered S z) u*p - gram S (centered S z) v*q*t
  let b := gram S (centered S z) v*q
  refine ⟨a,b,mean S z - a*mean S x - b*mean S y,?_⟩
  ext1 i
  unfold tail off linear
  rw [hu,hv]
  unfold a b Gauge.residual centered
  ring

end Spectrum

end Directions
