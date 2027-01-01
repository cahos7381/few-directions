/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Labels.LabelFrame

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Label

open Fibres Real
variable {A B : Finset ℂ} {H J : AddSubgroup ℂ} {x y t a b : ℂ} {e m n d r : ℕ}
variable {q : Fin d → ℂ} {v : Fin r → ℂ}
variable {C M k : ℕ}
variable (h : Frame q v A C e)

theorem Frame.cost (i : Option (Fin d)) (n z : Grid d) :
    (∀ x∈A, info q v A (n-z) x ≤ info q v h.target (n+shift i-z) (h.move i x)) ∧
    (∑ x∈A, (info q v h.target (n+shift i-z) (h.move i x) - info q v A (n-z) x)) ≤
      (r:ℝ)*e := by
  have hm : mono q (n+shift i-z)=mono q (shift i)*mono q (n-z) := by
    rw [←mono_add h.independent]
    congr 1
    abel
  have hs (j : Fin r) := transport (h.move_inj i) (h.move_diff i)
    (mono_ne h.independent _) (h.move_into i) (mono q (n-z)*v j)
  simp only [info,hm,mul_assoc]
  constructor
  · exact fun x hx => sum_le_sum fun j _ => (hs j).1 x hx
  simp_rw [←sum_sub_distrib]
  rw [sum_comm]
  have hh : (h.target.card:ℝ)-A.card ≤ e := by
    rw [sub_le_iff_le_add,add_comm]
    exact_mod_cast h.bound
  exact (sum_le_sum fun j _ => (hs j).2.trans hh).trans_eq (by simp)

include h in
theorem Frame.local_deficit (n : Grid d) (ha : Action A (d*m*e) (mono q n))
    {ρ : ℝ} (hρ : 0≤ρ) :
    (∑ x∈A, max ((r:ℝ)*ρ-info q v A n x) 0) ≤
      (r:ℝ)*(C*exp ρ + ρ*d*m)*e := by
  let F := fun j x => max (ρ-log (size A (line (mono q n*v j)) x)) 0
  have h₁ (x : ℂ) : max ((r:ℝ)*ρ-info q v A n x) 0 ≤ ∑ j, F j x := by
    apply max_le
    · have he : (r:ℝ)*ρ = ∑ _j : Fin r, ρ := by simp
      rw [he,info,←sum_sub_distrib]
      exact sum_le_sum fun j _ => le_max_left _ _
    exact sum_nonneg fun j _ => le_max_right _ _
  refine (sum_le_sum fun x _ => h₁ x).trans ?_
  rw [sum_comm]
  refine (sum_le_sum fun j _ =>
    action_deficit ha (h.vectors.ne_zero j) (h.step j) hρ).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring


end Label

end ComplexGap

end Directions.Critical
