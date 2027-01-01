/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Labels.LabelWeights

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Label

variable {V : Type*} [DecidableEq V] {X : Type*}
variable {U W : Finset V} {D : V → Finset X} {F : V → X → Finset V}
variable {d : ℕ} {y c : ℝ}

theorem weighted_anchor (hf : ∀ n∈U, ∀ x∈D n, F n x ⊆ U) :
    (∑ S∈U.powerset, ∑ n∈U∩S, weight D F S n) =
      ∑ n∈U, (((D n).filter fun x => n ∈ F n x).card:ℝ) := by
  have he := weighted_sum hf (fun n S => if n∈S then 1 else 0)
  simpa only [ite_mul,one_mul,zero_mul,←sum_filter,filter_mem_eq_inter,sum_const,
    nsmul_eq_mul,mul_one] using he

theorem weighted_size (hf : ∀ n∈U, ∀ x∈D n, F n x ⊆ U) (s : ℝ) :
    (∑ S∈U.powerset, ((S.card:ℝ)/s)* ∑ n∈U, weight D F S n) =
      (∑ n∈U, ∑ x∈D n, ((F n x).card:ℝ))/s := by
  simp_rw [div_mul_eq_mul_div,←sum_div,mul_sum]
  rw [weighted_sum hf (fun _ S => (S.card:ℝ))]

theorem collect {E : V → Finset X} {G : V → X → Finset V}
    (hf : ∀ n∈U, ∀ x∈D n, F n x ⊆ U) (hg : ∀ n∈W, ∀ x∈E n, G n x ⊆ U)
    (h : ∀ S : Finset V,
      c*(((d:ℝ)+1)*(∑ n∈U∩S, weight D F S n) -
        ((S.card:ℝ)/y^d)*∑ n∈U, weight D F S n) ≤
      y*d*((∑ n∈W, weight E G S n) - ∑ n∈U, weight D F S n)) :
    c*(((d:ℝ)+1)*(∑ n∈U, (((D n).filter fun x => n∈F n x).card:ℝ)) -
      (∑ n∈U, ∑ x∈D n, ((F n x).card:ℝ))/y^d) ≤
    y*d*((∑ n∈W, ((E n).card:ℝ)) - ∑ n∈U, ((D n).card:ℝ)) := by
  have hh := sum_le_sum (s:=U.powerset) (fun S _ => h S)
  rw [←mul_sum,←mul_sum,sum_sub_distrib,sum_sub_distrib,←mul_sum,
    weighted_total hg,weighted_total hf,weighted_anchor hf,weighted_size hf] at hh
  exact hh


end Label

end ComplexGap

end Directions.Critical
