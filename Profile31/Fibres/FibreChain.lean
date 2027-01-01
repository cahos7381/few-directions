/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Fibres.FibreBasic

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Fibres

/-! Entropy superadditivity for independent directions, by incidence counting. -/

open Real

variable {A B : Finset ℂ} {H J W : AddSubgroup ℂ} {x y : ℂ}

theorem transposed (A : Finset ℂ) (H : AddSubgroup ℂ) (f : ℂ → ℂ → ℝ) :
    (∑ x∈A, ∑ y∈cell A H x, f x y) = ∑ y∈A, ∑ x∈cell A H y, f x y := by
  simp only [cell,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  have he : y-x∈H ↔ x-y∈H := by rw [← neg_sub x y,H.neg_mem_iff]
  rw [he]

theorem product_bound (hd : ∀ t, t∈H → t∈J → t=0) (hH : H≤W) (hJ : J≤W)
    (A : Finset ℂ) :
    ∑ x∈A, size A H x * size A J x / size A W x ≤ (A.card:ℝ) := by
  calc
    _ = ∑ x∈A, ∑ _y∈cell A J x, size A H x / size A W x := by
      refine sum_congr rfl fun x _ => ?_
      rw [sum_const,nsmul_eq_mul,←mul_div_assoc,mul_comm (size A H x)]
      rfl
    _ = ∑ y∈A, ∑ x∈cell A J y, size A H x / size A W x :=
      transposed A J (fun x _ => size A H x / size A W x)
    _ ≤ ∑ _y∈A, (1:ℝ) := by
      refine sum_le_sum fun y hy => ?_
      have he : (∑ x∈cell A J y, size A H x / size A W x) =
          ∑ x∈cell A J y, size A H x / size A W y := by
        refine sum_congr rfl fun x hx => ?_
        unfold size
        rw [same_cell A (hJ (member.mp hx).2)]
      rw [he,←sum_div,div_le_one (size_pos W hy)]
      exact sum_size hd hH hJ A y
    _ = _ := by simp

theorem chain (hd : ∀ t, t∈H → t∈J → t=0) (hH : H≤W) (hJ : J≤W)
    (A : Finset ℂ) : entropy A H + entropy A J ≤ entropy A W := by
  have h (x : ℂ) (hx : x∈A) :
      log (size A H x)+log (size A J x)-log (size A W x) ≤
      size A H x * size A J x / size A W x - 1 := by
    have hp := size_pos H hx
    have hq := size_pos J hx
    have hr := size_pos W hx
    rw [←log_mul hp.ne' hq.ne',←log_div (by positivity) hr.ne']
    exact log_le_sub_one_of_pos (by positivity)
  have hu := sum_le_sum h
  rw [sum_sub_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,sum_add_distrib] at hu
  unfold entropy
  linarith only [hu,product_bound hd hH hJ A]

end Fibres

end ComplexGap

end Directions.Critical
