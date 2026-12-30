module

public import Addenda.Counting.SpectrumProjection

/-!
# Dimension-three energy bound with a per-direction error term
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

theorem Triple.direction (ho : Triple S u v w) (h : Clean S x y)
    (hd : ∀ i j, along x y d i j → along u v a i j) (b : ℂ) :
    (∑ t∈S.image (height x y d), energy (row S x y d t) u v w) ≤
      4 + ∑ t∈S.image (height x y d), scatter (row S x y d t) (height u w b) := by
  have hl := sum_le_sum (s:=S.image (height x y d))
    fun t _ => row_le (fun i hi j hj => hd i j (row_along hi hj)) (h.two d t) w b
  have he : (∑ t∈S.image (height x y d), power (row S x y d t) (liftProj u v w a b)) =
      power S (liftProj u v w a b) := row_sum S x y d _
  rw [← mul_sum,sum_add_distrib,← mul_sum,← mul_sum,he,ho.projection,mul_comm (4:ℝ),
    ← mul_add] at hl
  exact le_of_mul_le_mul_left hl (mass_pos ..)

theorem Triple.gap (ho : Triple S u v w) (h : Clean S x y)
    (hd : ∀ d : ℂ, ∃ a, ∀ i j, along x y d i j → along u v a i j)
    (g : ℂ → ℂ) :
    2*(3*(S.card:ℝ)-2*((dirs S x y).card:ℝ)) ≤
      ∑ d∈dirs S x y, ∑ t∈S.image (height x y d), scatter (row S x y d t) (height u w (g d)) := by
  choose f hf using hd
  have ht := sum_le_sum (s:=dirs S x y) fun d _ => ho.direction h (hf d) (g d)
  rw [split h,ho.energy_eq,sum_add_distrib,sum_const,nsmul_eq_mul] at ht
  linarith only [ht]

end Spectrum

end Directions
