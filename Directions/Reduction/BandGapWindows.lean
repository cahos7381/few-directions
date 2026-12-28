module

public import Directions.Occupancy.Basic

/-!
# Integer-shifted windows for deterministic energy averaging
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

variable {α : Type*} {a : ℕ} {t x y : ℝ} {i : ℤ}

/-- Membership indices for the sliding interval of length a*t. -/
def windows (a : ℕ) (t x : ℝ) : Finset ℤ :=
  Ico ⌊x / t⌋ (⌊x / t⌋ + a)

@[simp]
theorem windows_card (a : ℕ) (t x : ℝ) :
    (windows a t x).card = a := by
  rw [windows, Int.card_Ico]
  omega

theorem floor_step (ht : 0 < t) (hxy : x - y ≤ t) :
    ⌊x / t⌋ ≤ ⌊y / t⌋ + 1 := by
  rw [← Int.floor_add_one]
  apply Int.floor_mono
  rw [← div_self ht.ne', ← add_div, div_le_div_iff_of_pos_right ht]
  linarith

theorem common_windows (a : ℕ) (ht : 0 < t) (hxy : |x-y| ≤ t) :
    a - 1 ≤ (windows a t x ∩ windows a t y).card := by
  let b := max ⌊x / t⌋ ⌊y / t⌋
  have h₁ := floor_step ht (abs_le.mp hxy).2
  have h₂ := floor_step ht (show y - x ≤ t by linarith [(abs_le.mp hxy).1])
  have hsub : Ico b (b + (a:ℤ) - 1) ⊆ windows a t x ∩ windows a t y := by
    intro j hj
    obtain ⟨hl,hr⟩ := mem_Ico.mp hj
    unfold b at hl hr
    simp only [windows,mem_inter,mem_Ico]
    omega
  have h := card_le_card hsub
  rw [Int.card_Ico] at h
  omega

theorem window_bound_one (ht : 0 < t)
    (hx : i ∈ windows a t x) (hy : i ∈ windows a t y) :
    x - y ≤ a * t := by
  have h₁ := (mem_Ico.mp hx).1
  have h₂ := (mem_Ico.mp hy).2
  have h₃ : (⌊x/t⌋:ℝ) + 1 ≤ (⌊y/t⌋:ℝ) + (a:ℝ) := by
    exact_mod_cast (show ⌊x/t⌋ + 1 ≤ ⌊y/t⌋ + (a:ℤ) by omega)
  have h₄ : (x-y) / t ≤ (a:ℝ) := by
    rw [sub_div]
    linarith [Int.lt_floor_add_one (x/t),Int.floor_le (y/t)]
  exact (div_le_iff₀ ht).mp h₄

theorem window_bound (ht : 0 < t)
    (hx : i ∈ windows a t x) (hy : i ∈ windows a t y) :
    |x-y| ≤ a * t := by
  apply abs_le.mpr
  exact ⟨by linarith [window_bound_one ht hy hx],window_bound_one ht hx hy⟩

/-- Sum a charge over all the windows in which a point or edge appears. -/
theorem sum_windows (S : Finset α) (W : Finset ℤ) (A : α → Finset ℤ)
    (f : α → ℝ) (h : ∀ p ∈ S, A p ⊆ W) :
    ∑ i ∈ W, ∑ p ∈ S with i ∈ A p, f p =
      ∑ p ∈ S, ((A p).card : ℝ) * f p := by
  simp_rw [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro p hp
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (h p hp),sum_const,nsmul_eq_mul]

end BandGap

end Directions
