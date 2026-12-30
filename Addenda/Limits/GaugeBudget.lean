module

public import Addenda.Limits.GaugeFibers

/-!
# A weighted direction bound for labeled lists in the complex affine plane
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

def holds (S : Finset ι) (x : ι → ℂ) := ∃ i∈S, ∃ j∈S, x i ≠ x j

def capacity (S : Finset ι) (x y : ι → ℂ) (M : ℂ → ℕ) :=
  ∀ d∈dirs S x y, ∀ t, holds (row S x y d t) x → (row S x y d t).card ≤ M d

theorem bill_const (hc : Chart S x y) (ha : A ⊆ S)
    (h : ∀ i j, x i=x j → y i=y j → u i=u j ∧ v i=v j)
    (hn : ¬holds A x) : bill A u v = 0 := by
  apply sum_eq_zero
  intro i hi
  apply sum_eq_zero
  intro j hj
  have he : x i=x j := by_contra fun hn' => hn ⟨i,hi,j,hj,hn'⟩
  obtain ⟨hu,hv⟩ := h i j he (hc.sep i (ha hi) j (ha hj) he)
  simp [lengthSq,hu,hv]

theorem bill_proj (h : ∀ i∈A, ∀ j∈A, along u v d i j) :
    (normSq d+1)*bill A u v = scatter A (proj u v d) := by
  simp only [bill,scatter,mul_sum]
  exact sum_congr rfl fun i hi => sum_congr rfl fun j hj => (h i hi j hj).length

theorem row_bound (hc : Chart S x y)
    (h : ∀ i j, x i=x j → y i=y j → u i=u j ∧ v i=v j)
    (hd : ∀ i j, along x y d i j → along u v a i j)
    (hm : holds (row S x y d t) x → (row S x y d t).card ≤ m) :
    (normSq a+1)*bill (row S x y d t) u v ≤
      2*(m:ℝ)*power (row S x y d t) (proj u v a) := by
  by_cases hh : holds (row S x y d t) x
  · rw [bill_proj (d:=a) (fun i hi j hj => hd i j (row_along hi hj))]
    exact (scatter_le _ _).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hm hh)) (by norm_num)) (power_nonneg _ _))
  rw [bill_const hc (row_sub ..) h hh,mul_zero]
  exact mul_nonneg (by positivity) (power_nonneg ..)

theorem dir_bound (hc : Chart S x y) (ho : Ortho S u v)
    (h : ∀ i j, x i=x j → y i=y j → u i=u j ∧ v i=v j)
    (hd : ∀ i j, along x y d i j → along u v a i j)
    (hm : ∀ t, holds (row S x y d t) x → (row S x y d t).card ≤ m) :
    (∑ t∈S.image (height x y d), bill (row S x y d t) u v) ≤ 2*(m:ℝ) := by
  have he := sum_le_sum (s:=S.image (height x y d)) (fun t _ => row_bound hc h hd (hm t))
  have hs : (∑ t∈S.image (height x y d), power (row S x y d t) (proj u v a)) =
      power S (proj u v a) := row_sum S x y d _
  rw [← mul_sum,← mul_sum,hs,ho.proj_power,mul_comm (2*(m:ℝ))] at he
  exact le_of_mul_le_mul_left he (add_pos_of_nonneg_of_pos (normSq_nonneg _) zero_lt_one)

theorem weighted (hc : Chart S x y) {M : ℂ → ℕ} (hm : capacity S x y M) :
    2*S.card ≤ ∑ d∈dirs S x y, M d := by
  obtain ⟨u,v,ho,h,hd⟩ := hc.spans.normalize
  have he (d) (he : d∈dirs S x y) :
      (∑ t∈S.image (height x y d), bill (row S x y d t) u v) ≤ 2*(M d:ℝ) := by
    obtain ⟨a,ha⟩ := hd d
    exact dir_bound hc ho h ha (hm d he)
  have hu := sum_le_sum he
  rw [split_energy hc h,← mul_sum] at hu
  have hv : bill S u v = 4*(S.card:ℝ) := ho.total
  rw [hv] at hu
  apply Nat.cast_le (α:=ℝ) |>.mp
  rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sum]
  linarith only [hu]

end Gauge

end Directions
