module

public import Addenda.Limits.GaugeFrame

/-!
# Two orthogonal unit columns and the projection onto one direction
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Gauge

open scoped Classical
variable {ι : Type} {S A B : Finset ι} {x y z u v : ι → ℂ} {i j k l : ι}
  {a b c d t : ℂ} {D E : Finset ℂ} {n m r : ℕ}

structure Ortho (S : Finset ι) (u v : ι → ℂ) : Prop where
  left : power S u = 1
  right : power S v = 1
  su : ∑ i∈S, u i = 0
  sv : ∑ i∈S, v i = 0
  zero : gram S v u = 0

def along (x y : ι → ℂ) (d : ℂ) (i j : ι) :=
  y i - y j = d * (x i - x j)

theorem spans.normalize (h : spans S x y) :
    ∃ u v : ι → ℂ, Ortho S u v ∧
      (∀ i j, x i=x j → y i=y j → u i=u j ∧ v i=v j) ∧
      ∀ d : ℂ, ∃ e : ℂ, ∀ i j, along x y d i j → along u v e i j := by
  obtain ⟨t,ht⟩ := h.orthogonal
  obtain ⟨a,ha,hu⟩ := make_unit h.center_power
  obtain ⟨b,_,hv⟩ := make_unit (h.residual_power t)
  let u i := a*centered S x i
  let v i := b*residual S x y t i
  have hs := h.nonempty
  refine ⟨u,v,⟨hu,hv,?_,?_,?_⟩,?_,?_⟩
  · simp only [u,← mul_sum,centered_sum hs,mul_zero]
  · simp only [v,residual,← mul_sum,sum_sub_distrib,centered_sum hs,mul_zero,sub_self]
  · have hg : gram S v u = b*gram S (residual S x y t) (centered S x)*conj a := by
      unfold gram u v
      rw [mul_sum,sum_mul]
      apply sum_congr rfl
      intro i _
      rw [map_mul]
      ring
    rw [hg,ht,mul_zero,zero_mul]
  · intro i j hx hy
    simp only [u,v,residual,centered,hx,hy,and_self]
  intro d
  refine ⟨b*(d-t)/a,?_⟩
  intro i j he
  unfold along at he ⊢
  unfold u v residual centered
  field_simp
  linear_combination he

def lengthSq (u v : ι → ℂ) (i j : ι) :=
  normSq (u i-u j) + normSq (v i-v j)

theorem Ortho.total (h : Ortho S u v) :
    ∑ i∈S, ∑ j∈S, lengthSq u v i j = 4*(S.card : ℝ) := by
  simp only [lengthSq,sum_add_distrib]
  change scatter S u + scatter S v = _
  rw [scatter_centered h.su,scatter_centered h.sv,h.left,h.right]
  ring

def proj (u v : ι → ℂ) (d : ℂ) (i : ι) := conj d * v i + u i

theorem Ortho.proj_power (h : Ortho S u v) (d : ℂ) :
    power S (proj u v d) = normSq d + 1 := by
  unfold proj
  rw [power_ortho h.zero,normSq_conj,h.left,h.right,mul_one]

theorem along.length (h : along u v d i j) :
    (normSq d + 1)*lengthSq u v i j =
      normSq (proj u v d i - proj u v d j) := by
  have he : proj u v d i - proj u v d j = (↑(normSq d)+1:ℂ)*(u i-u j) := by
    unfold proj
    rw [← mul_conj]
    unfold along at h
    linear_combination conj d * h
  rw [he,normSq_mul,← ofReal_one,← ofReal_add,normSq_ofReal]
  unfold lengthSq
  rw [show v i-v j = _ from h,normSq_mul]
  ring

end Gauge

end Directions
