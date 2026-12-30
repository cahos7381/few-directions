/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.WildCost

/-!
# The space-time rectangle and its displacement budget
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Projection.Raw

open Wiring Function

variable {P : Finset ℂ} {i j k l : ℤ} {x y : ℂ}

def labels (P : Finset ℂ) := Ico (0:ℤ) (count P:ℤ)

def box (P : Finset ℂ) := labels P ×ˢ sites P

@[simp] theorem mem_labels : j ∈ labels P ↔ valid P j := mem_Ico

@[simp] theorem labels_card (P : Finset ℂ) : (labels P).card = count P := by
  rw [labels,Int.card_Ico]
  omega

@[simp] theorem box_card (P : Finset ℂ) : (box P).card = count P * P.card := by
  rw [box,card_product,labels_card,sites_card]

theorem mem_box : (j,i) ∈ box P ↔ valid P j ∧ live P i := by
  simp only [box,mem_product,mem_labels,mem_sites]


theorem sum_ranks (hp : Clean P) (j : ℤ) {M : Type*} [AddCommMonoid M] (f : ℤ → M) :
    ∑ i ∈ sites P, f i = ∑ i ∈ sites P, f (rank P j i) := by
  symm
  apply sum_nbij' (rank P j) (invFun (rank P j))
  · intro i hi
    exact mem_sites.mpr (rank_live hp _ (mem_sites.mp hi))
  · intro i hi
    rw [mem_sites, ← live_iff (j:=j) hp, invFun_eq ((rank_bij hp j).2 i)]
    exact mem_sites.mp hi
  · exact fun i _ => leftInverse_invFun (rank_bij hp j).1 i
  · exact fun i _ => invFun_eq ((rank_bij hp j).2 i)
  exact fun _ _ => rfl

theorem budget (hp : Clean P) (J : Finset ℤ) (k : ℤ) :
    ∑ j ∈ J, ∑ i ∈ sites P, |rank P (j+k) i - rank P j i| ≤ |k| * (P.card:ℤ)^2 := by
  rw [sum_comm]
  refine (sum_le_sum fun i hi => travel hp (mem_sites.mp hi) J k).trans ?_
  rw [sum_const,sites_card,nsmul_eq_mul]
  exact le_of_eq (by ring)

end Directions.BandGap.Lift.Rank.Projection.Raw
