module

public import Lift30.Background.Groups.BoundedCoverBoundary

/-!
# Recovering the cost of a split collision budget
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Pressure.Cover

open scoped Classical Pointwise
open Energy Incidence CompleteViews.Rates
variable {G : Type*} [CommGroup G] [DecidableEq G] {A B : Finset G} {x y z : G}
  {k a b n m N u v w h t : ℕ}
variable {c d p q : G} {l i j : ℕ}
variable {H X Y U V : Finset G}
theorem split_spread (hz : z∈A*A) :
    spread A≤(excess A z)^2+(2*lost A-excess A z)^2 := by
  have he : ∑ x∈(A*A).erase z, excess A x=2*lost A-excess A z := by
    rw [←excess_sum,←sum_erase_add _ _ hz,Nat.add_sub_cancel]
  unfold spread
  rw [←sum_erase_add _ _ hz,add_comm,←he]
  refine Nat.add_le_add_left ?_ _
  rw [sq,sum_mul]
  apply sum_le_sum
  intro i hi
  rw [sq]
  exact Nat.mul_le_mul_left _ (single_le_sum (fun _ _ => Nat.zero_le _) hi)

variable (bnd : Critical A k)
include bnd

theorem Critical.room :
    4*(lost A)^2 ≤ spread A+4*lost A+4 := by
  have h := weight bnd.toFull.ne (fun z => (diag_le A z).trans bnd.quota)
  have ht := bnd.margin
  have hk := bnd.quota
  have hu := bnd.toFull.quot
  have hw := marked_le A
  nlinarith

theorem Critical.limit_case (hs : spread A+4*lost A+4≤4*(lost A)^2) :
    Small A ∧ (∀ x∈A, x*x∈restricted A) ∧
      (∀ z∈A*A, excess A z=0 ∨ diag A z=k) := by
  rw [←small_iff bnd.toFull.ne,←marked_iff,←product_iff bnd.quota]
  have h₁ := lower bnd.toFull.ne
  have h₂ := upper (fun z => (diag_le A z).trans bnd.quota)
  have h₃ := marked_le A
  have hk := bnd.quota
  have hn := bnd.toFull.quot
  have ht := bnd.margin
  unfold EqLower EqUpper
  exact ⟨by nlinarith,by nlinarith,by nlinarith⟩

theorem Critical.find (hd : 3≤lost A) : ∃ z∈A*A, 2*lost A≤excess A z+2 := by
  by_contra! hh
  have he (z) : excess A z≤2*lost A-4 := by
    by_cases hz : z∈A*A
    · have := hh z hz
      obtain ⟨r,hr⟩ := even_excess A z
      omega
    have hv : z∉restricted A := fun h => hz (restricted_subset _ h)
    rw [excess,empty hv,card_empty]
    omega
  have h := spread_le he
  rw [Nat.sub_mul] at h
  have hu : 4*(2*lost A)≤2*lost A*(2*lost A) := Nat.mul_le_mul_right _ (by omega)
  have hm := bnd.room
  have hv := Nat.sub_add_cancel hu
  nlinarith

end Pressure.Cover

end Directions
