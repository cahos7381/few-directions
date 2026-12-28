module

public import Directions.Occupancy.OccupancyInside

/-!
# Weights for observer incidences and the lower bound
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical
namespace Directions
namespace Occupancy

variable {P V S : Finset ℂ} {a b c x y z u d : ℂ}

/-- Count one per internal support endpoint and two per transversal endpoint. -/
def weight (V : Finset ℂ) (x a : ℂ) : ℕ :=
  if x = a then 0 else
  if a ∈ supports V x then if x ∈ V then 1 else 0 else 2

theorem weight_le (V : Finset ℂ) (x a : ℂ) : weight V x a ≤ 2 := by
  unfold weight
  split_ifs <;> decide

theorem weight_total (V : Finset ℂ) (x : ℂ) :
    (∑ a ∈ V, weight V x a) + (if x ∈ V then 1 else 2) * (supports V x).card +
      (if x ∈ V then 2 else 0) = 2 * V.card := by
  let f (a : ℂ) : ℕ := if a ∈ supports V x then (if x ∈ V then 1 else 2) else 0
  have hf : (∑ a ∈ V, f a) = (if x ∈ V then 1 else 2) * (supports V x).card := by
    unfold f
    rw [sum_ite_mem,inter_eq_right.mpr (show supports V x ⊆ V from filter_subset ..),sum_const]
    simp only [smul_eq_mul,mul_comm]
  have hg : (∑ a ∈ V, if x = a then 2 else 0) = (if x ∈ V then 2 else 0 : ℕ) := by
    rw [sum_ite_eq]
  rw [← hf,← hg,← sum_add_distrib,← sum_add_distrib,mul_comm 2]
  apply sum_const_nat
  intro a _
  by_cases he : x = a
  · simp [weight,f,he,mem_supports]
  unfold f weight
  split_ifs <;> decide

/-- Twice the number of exteriorly indexed interior points, plus the marked ones. -/
def bonus (V : Finset ℂ) (x : ℂ) : ℕ :=
  if x ∈ interior (convexHull ℝ (V : Set ℂ)) then
    (if x ∈ V then 1 else 2) else 0

theorem lower (hg : General P) (hs : V ⊆ P) (hx : x ∈ P) (hn : 2 ≤ V.card) :
    2*(V.card-2) + 2*bonus V x ≤ ∑ a ∈ V, weight V x a := by
  have h := weight_total V x
  have hm := supports_le hg hs hx
  unfold bonus
  by_cases hi : x ∈ interior (convexHull ℝ (V : Set ℂ))
  · rw [inner_supports hi,card_empty] at h
    rw [ite_eq_left hi]
    split_ifs at h ⊢ <;> omega
  rw [ite_eq_right hi]
  split_ifs at h <;> omega

end Occupancy
end Directions
