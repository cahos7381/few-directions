/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Orders.CGDimension

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

variable {T : Finset Point} {p : Point} {S : Finset Chart} {U : Finset ℂ}
variable {d k n m : ℕ} {q : Fin d → ℂ}

namespace MixedRank
open Fibres Real
variable {A B : Finset ℂ} {H : AddSubgroup ℂ} {r e : ℕ}
variable {ι : Type*} {v : ι → ℂ} {x t u : ℂ}

/-- The graph of log(1+x) lies above every chord through the origin. -/
theorem log_chord {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a * log (1+b) ≤ b * log (1+a) := by
  have hb := ha.trans hab
  have h₁ : a/(1+a) ≤ log (1+a) := by
    have hu := log_le_sub_one_of_pos (show 0 < (1+a)⁻¹ by positivity)
    rw [log_inv] at hu
    rw [show a/(1+a) = 1-(1+a)⁻¹ by field_simp; ring]
    linarith
  have h₂ : log (1+b)-log (1+a) ≤ (b-a)/(1+a) := by
    have hv := log_le_sub_one_of_pos (show 0 < (1+b)/(1+a) by positivity)
    rw [log_div (by positivity) (by positivity)] at hv
    exact hv.trans_eq (by field_simp; ring)
  have h₃ := mul_le_mul_of_nonneg_left h₂ ha
  have h₄ := mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hab)
  rw [←mul_div_assoc, mul_comm (b-a), mul_div_assoc] at h₄
  linarith only [h₃,h₄]

private def alive (A B : Finset ℂ) (x : ℂ) := B.filter fun t => x+t ∈ A

private theorem count (h : Moves A r B) :
    B.card * (A.card-r) ≤ ∑ x ∈ A, (alive A B x).card := by
  calc
    _ = ∑ _ ∈ B, (A.card-r) := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ t ∈ B, (A.filter fun x => x+t ∈ A).card :=
      sum_le_sum fun t ht => survivors (h t ht)
    _ = _ := by simp_rw [alive, card_filter]; rw [Finset.sum_comm]

private theorem local_bound (hx : x ∈ A) (h₀ : 0 ∉ B) (hs : ∀ t ∈ B, t ∈ H) :
    ((alive A B x).card:ℝ) * log (1+B.card:ℝ) ≤ (B.card:ℝ) * log (size A H x) := by
  have hc : 1 + (alive A B x).card ≤ (cell A H x).card := by
    have ht : (0:ℂ) ∉ alive A B x := by
      intro h; exact h₀ (mem_filter.mp h).1
    rw [add_comm, ← card_insert_of_notMem ht]
    apply card_le_card_of_injOn (x+·)
    · intro t h
      change x+t ∈ cell A H x
      rcases mem_insert.mp h with rfl | h
      · rw [add_zero]; exact cell_self H hx
      rw [member, add_sub_cancel_left]
      exact ⟨(mem_filter.mp h).2, hs _ (mem_filter.mp h).1⟩
    exact fun _ _ _ _ he => add_left_cancel he
  have hl : (alive A B x).card ≤ B.card := card_le_card (filter_subset _ _)
  exact (log_chord (by positivity) (Nat.cast_le.mpr hl)).trans
    (mul_le_mul_of_nonneg_left (log_le_log (by positivity)
      (by unfold size; exact_mod_cast hc)) (by positivity))

/-- A family of cheap shifts in one subgroup gives an entropy charge. -/
theorem charge (h : Moves A r B) (h₀ : 0 ∉ B) (hs : ∀ t ∈ B, t ∈ H) :
    ((A.card-r:ℕ):ℝ) * log (1+B.card:ℝ) ≤ entropy A H := by
  by_cases hb : B.card = 0
  · simpa [hb] using entropy_nonnegative A H
  have hn := sum_le_sum (s:=A) (fun x hx => local_bound hx h₀ hs)
  rw [←sum_mul, ←mul_sum] at hn
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α:=ℝ) |>.mpr (Nat.pos_of_ne_zero hb))
  rw [← mul_assoc]
  have hc : (B.card:ℝ) * ((A.card-r:ℕ):ℝ) ≤ ∑ x ∈ A, ((alive A B x).card:ℝ) :=
    by exact_mod_cast count h
  exact (mul_le_mul_of_nonneg_right hc
    (log_nonneg (show 1≤1+(B.card:ℝ) by simp))).trans hn

theorem many (hk : 2*r ≤ A.card) (h : Moves A r B) (h₀ : 0 ∈ B)
    (hs : ∀ t ∈ B, t ∈ H) :
    (A.card:ℝ)/2 * log B.card ≤ entropy A H := by
  have hm : Moves A r (B.erase 0) := fun t ht => h t (mem_of_mem_erase ht)
  have hu := charge hm (notMem_erase _ _) (fun t ht => hs t (mem_of_mem_erase ht))
  have hb := card_pos.mpr (show B.Nonempty from ⟨0,h₀⟩)
  rw [card_erase_of_mem h₀, Nat.cast_sub hb, Nat.cast_one, add_sub_cancel] at hu
  have hy : (A.card:ℝ) ≤ 2*((A.card-r:ℕ):ℝ) := by
    exact_mod_cast (show A.card≤2*(A.card-r) by omega)
  exact (mul_le_mul_of_nonneg_right (by linarith only [hy])
    (log_nonneg (by exact_mod_cast hb))).trans hu

end MixedRank

end ComplexGap


end Directions.Critical
