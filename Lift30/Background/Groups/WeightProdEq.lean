module

public import Lift30.Background.Groups.WeightDiffEq

/-!
# Restrictions for the exceptional product and the tangents
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Pressure

open scoped Classical Pointwise
open Energy Incidence
variable {G : Type*} [CommGroup G] [DecidableEq G] {A B : Finset G} {x y z : G}
  {k a b n m N u v w h t : ℕ}

theorem marked_iff (A : Finset G) :
    marked A=A.card ↔ ∀ x∈A, x*x∈restricted A := by
  have h := sum_sdiff (f:=diag A) (restricted_subset A)
  rw [diag_sum] at h
  unfold marked
  rw [←h,eq_comm,Nat.add_eq_right,sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  constructor
  · intro he x hx
    by_contra hh
    have hv := he _ (mem_sdiff.mpr ⟨mul_mem_mul hx hx,hh⟩)
    exact (card_pos.mpr (show (A.filter fun y => y*y=x*x).Nonempty from
      ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩)).ne' hv
  intro he z hz
  unfold diag
  rw [card_eq_zero]
  apply eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨ha,rfl⟩ := mem_filter.mp hx
  exact (mem_sdiff.mp hz).2 (he x ha)

theorem spread_iff (A : Finset G) :
    spread A=4*(lost A)^2 ↔ ∀ z∈A*A, excess A z=0 ∨ excess A z=2*lost A := by
  have hh := sum_eq_sum_iff_of_le (s:=A*A)
    (fun z _ => Nat.mul_le_mul_right (excess A z) (excess_le A z))
  rw [←mul_sum,excess_sum,show 2*lost A*(2*lost A)=4*(lost A)^2 by ring] at hh
  unfold spread
  simp_rw [sq] at *
  rw [hh]
  refine forall_congr' fun z => forall_congr' fun _ => ?_
  exact ⟨fun he => or_iff_not_imp_left.mpr (fun h => Nat.eq_of_mul_eq_mul_right
    (Nat.pos_of_ne_zero h) he),fun h => by rcases h with h|h <;> simp [h]⟩

theorem product_iff (hk : (torsion A).card≤k) :
    EqUpper A k ↔ ∀ z∈A*A, excess A z=0 ∨ diag A z=k := by
  have h := sum_eq_sum_iff_of_le (s:=A*A) (fun z _ => price ((diag_le A z).trans hk))
  simp only [sum_add_distrib,←mul_sum,diag_sum,sum_s,excess_sum,
    sum_ite_mem,inter_eq_right.mpr (restricted_subset A)] at h
  unfold EqUpper spread marked
  rw [energy_eq,h]
  refine forall_congr' fun z => forall_congr' fun _ => ?_
  by_cases hz : z∈restricted A
  · rw [density,ite_eq_left hz,ite_eq_left hz]
    constructor
    · intro he
      by_cases h₀ : excess A z=0
      · exact .inl h₀
      exact .inr (Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero h₀) (by nlinarith))
    rintro (he|he) <;> rw [he] <;> ring
  rw [density,ite_eq_right hz,ite_eq_right hz,excess,empty hz,card_empty]
  simp

end Pressure

end Directions
