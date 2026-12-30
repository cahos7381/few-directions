module

public import Addenda.Counting.SpectrumGap

/-!
# The exact budget for dropping entire slope classes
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

def charge (S : Finset ι) (x y u z : ι → ℂ) (d b : ℂ) :=
  ∑ t∈S.image (height x y d), scatter (row S x y d t) (height u z b)

def cost (S : Finset ι) (x y z : ι → ℂ) (D : Finset ℂ) (g : ℂ → ℂ) :=
  ∑ d∈dirs S x y \ D, charge S x y x z d (g d)

theorem cost_empty (S : Finset ι) (x y z : ι → ℂ) (g : ℂ → ℂ) :
    cost S x y z ∅ g = loss S x y z g := by
  simp only [cost,sdiff_empty,charge,loss]

theorem charge_nonneg (S : Finset ι) (x y u z : ι → ℂ) (d b : ℂ) :
    0 ≤ charge S x y u z d b :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => normSq_nonneg _

theorem cost_nonneg (S : Finset ι) (x y z : ι → ℂ) (D : Finset ℂ) (g : ℂ → ℂ) :
    0 ≤ cost S x y z D g :=
  sum_nonneg fun _ _ => charge_nonneg ..

theorem charge_zero_le (h : Clean S x y) (h₀ : power S w = 1) (u : ι → ℂ) (d : ℂ) :
    charge S x y u w d 0 ≤ 4 := by
  have ht : height u w 0 = w := by ext1 i; simp [height]
  rw [charge,ht]
  have hs (t) (_ : t∈S.image (height x y d)) :
      scatter (row S x y d t) w ≤ 4*power (row S x y d t) w := by
    apply (scatter_le _ _).trans
    apply mul_le_mul_of_nonneg_right _ (power_nonneg ..)
    have : ((row S x y d t).card:ℝ) ≤ 2 := by exact_mod_cast h.two d t
    linarith
  have he : (∑ t∈S.image (height x y d), power (row S x y d t) w) = power S w :=
    row_sum S x y d _
  have hu := sum_le_sum hs
  rwa [← mul_sum,he,h₀,mul_one] at hu

theorem Triple.partial (ho : Triple S u v w) (h : Clean S x y)
    (hd : ∀ d : ℂ, ∃ a, ∀ i j, along x y d i j → along u v a i j)
    (D : Finset ℂ) (g : ℂ → ℂ) :
    2*(3*(S.card:ℝ)-2*((dirs S x y).card:ℝ)-2*(D.card:ℝ)) ≤
      ∑ d∈dirs S x y \ D, charge S x y u w d (g d) := by
  let f (d : ℂ) := if d ∈ D then 0 else g d
  have ht := ho.gap h hd f
  change _ ≤ ∑ d∈dirs S x y, charge S x y u w d (f d) at ht
  have hs : (∑ d∈dirs S x y \ D, charge S x y u w d (f d)) =
      ∑ d∈dirs S x y \ D, charge S x y u w d (g d) :=
    sum_congr rfl fun d he => by rw [show f d = g d from ite_eq_right (mem_sdiff.mp he).2]
  have hu : (∑ d∈dirs S x y ∩ D, charge S x y u w d (f d)) ≤ ∑ _d∈D, (4:ℝ) := by
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg inter_subset_right
      (fun _ _ _ => by norm_num : ∀ i∈D, i ∉ dirs S x y ∩ D → (0:ℝ) ≤ 4))
    apply sum_le_sum
    intro d he
    rw [show f d = 0 from ite_eq_left (mem_inter.mp he).2]
    exact charge_zero_le h ho.third u d
  have he : (dirs S x y) \ ((dirs S x y) ∩ D) = (dirs S x y) \ D := by
    ext d
    simp only [mem_sdiff,mem_inter]
    tauto
  rw [← sum_sdiff (inter_subset_left (s₁:=dirs S x y) (s₂:=D)),he,hs] at ht
  rw [sum_const,nsmul_eq_mul] at hu
  linarith only [ht,hu]

end Spectrum

end Directions
