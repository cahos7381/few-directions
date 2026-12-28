module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Counting sharp drops of local direction counts
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions

namespace BandGap
/-- Count shrinkage steps with ratio exceeding `ρ`. -/
def falls (u : ℕ → ℝ) (ρ : ℝ) (H : ℕ) :=
  (range H).filter fun j => ρ * u (j + 1) < u j

variable {u : ℕ → ℝ} {ρ k : ℝ} {H L : ℕ}

theorem falls_mul (hu : Antitone u) (hρ : 1 < ρ) (H : ℕ) :
    ρ ^ (falls u ρ H).card * u H ≤ u 0 := by
  induction H with
  | zero => simp [falls]
  | succ H ih =>
    have hn : H ∉ falls u ρ H :=
      fun h => (Nat.lt_irrefl H) (mem_range.mp (mem_filter.mp h).1)
    have hp : 0 < ρ := lt_trans zero_lt_one hρ
    have hs : falls u ρ (H + 1) =
        if ρ * u (H + 1) < u H then insert H (falls u ρ H) else falls u ρ H := by
      unfold falls
      rw [range_add_one, filter_insert]
    rw [hs]
    split
    · rename_i hd
      rw [card_insert_of_notMem hn, pow_succ, mul_assoc]
      exact le_trans (mul_le_mul_of_nonneg_left hd.le (by positivity)) ih
    · exact le_trans (mul_le_mul_of_nonneg_left (hu (Nat.le_succ H)) (by positivity)) ih

theorem falls_le (hu : Antitone u) (hρ : 1 < ρ) (hk : 0 < k)
    (hstart : u 0 ≤ ρ ^ L * k) (hstop : k ≤ u H) :
    (falls u ρ H).card ≤ L := by
  by_contra! h
  have hl := mul_lt_mul_of_pos_right (pow_lt_pow_right₀ hρ h) hk
  have hp : 0 < ρ := lt_trans zero_lt_one hρ
  exact (not_le_of_gt hl) <| calc
    _ ≤ ρ ^ (falls u ρ H).card * u H := mul_le_mul_of_nonneg_left hstop (by positivity)
    _ ≤ u 0 := falls_mul hu hρ H
    _ ≤ _ := hstart

variable {α : Type*}

def poor (W : Finset α) (u : α → ℕ → ℝ) (ρ : ℝ) (j : ℕ) :=
  W.filter fun x => ρ * u x (j + 1) < u x j

theorem count_one {β : Type*} (D : Finset β) (P : β → Prop) [DecidablePred P] :
      (D.filter P).card = ∑ d ∈ D, if P d then 1 else 0 := by
    rw [← sum_filter]
    simp

theorem poor_sum (W : Finset α) (u : α → ℕ → ℝ) (ρ : ℝ) (H : ℕ) :
    ∑ j ∈ range H, (poor W u ρ j).card = ∑ x ∈ W, (falls (u x) ρ H).card := by
  unfold poor falls
  simp_rw [count_one]
  rw [sum_comm]

theorem poor_pick (W : Finset α) (u : α → ℕ → ℝ) (hH : 0 < H) (hρ : 1 < ρ)
    (hk : 0 < k) (hu : ∀ x ∈ W, Antitone (u x))
    (hstart : ∀ x ∈ W, u x 0 ≤ ρ ^ L * k) (hstop : ∀ x ∈ W, k ≤ u x H) :
    ∃ j < H, (poor W u ρ j).card * H ≤ W.card * L := by
  have hs : ∑ j ∈ range H, (poor W u ρ j).card ≤ W.card * L := by
    rw [poor_sum]
    simpa using sum_le_card_nsmul W (fun x => (falls (u x) ρ H).card) L
      (fun x hx => falls_le (hu x hx) hρ hk (hstart x hx) (hstop x hx))
  by_contra! hf
  have hg : ∑ _j ∈ range H, W.card * L <
      ∑ j ∈ range H, (poor W u ρ j).card * H :=
    sum_lt_sum_of_nonempty ⟨0,mem_range.mpr hH⟩ fun j hj => hf j (mem_range.mp hj)
  rw [sum_const, card_range, smul_eq_mul, Nat.mul_comm H, ← sum_mul] at hg
  exact (not_lt_of_ge (Nat.mul_le_mul_right H hs)) hg

end BandGap

end Directions
