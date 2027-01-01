/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Angular.MixBudget
public import Frontier.Flows.RichPairs

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Polar

open Real

variable {P : Finset ℂ} {B m : ℕ}

/-- The line-tail term is summed before applying any dyadic decomposition. -/
def harmonic (j : ℕ) : ℝ := 1/(j+1:ℝ)

theorem harmonic_pos (j : ℕ) : 0 < harmonic j := by unfold harmonic; positivity

theorem log_harmonic (m : ℕ) :
    Real.log (m+1:ℝ) ≤ ∑ j ∈ range m, harmonic j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ,sum_range_succ]
    let x := (m:ℝ)+1
    have hx : 0 < x := by unfold x; positivity
    have h := Real.log_le_sub_one_of_pos (show 0 < (x+1)/x by positivity)
    rw [Real.log_div (by positivity) hx.ne',add_div,div_self hx.ne'] at h
    change Real.log (x+1) ≤ _ + 1/x
    change Real.log x ≤ _ at ih
    linarith

theorem log_layers (hm : m ≤ B) :
    Real.log (m:ℝ) ≤ ∑ j ∈ range B, if j+1 ≤ m then harmonic j else 0 := by
  rw [←sum_filter,show ((range B).filter (fun j => j+1 ≤ m)) = range m by
    ext; simp only [mem_filter,mem_range]; omega]
  by_cases h : m = 0
  · simp [h]
  exact (Real.log_le_log (by positivity) (le_add_of_nonneg_right zero_le_one)).trans
    (log_harmonic m)

theorem harmonic_sq_sum (B : ℕ) :
    (∑ j ∈ range B, (harmonic j)^2) ≤ 2 - 2*harmonic B := by
  induction B with
  | zero => norm_num [harmonic]
  | succ B ih =>
    rw [sum_range_succ]
    have hh : (harmonic B)^2 ≤ 2*harmonic B - 2*harmonic (B+1) := by
      rw [harmonic,harmonic,Nat.cast_succ]
      field_simp
      linarith only [Nat.cast_nonneg B (α:=ℝ)]
    linarith only [ih,hh]

theorem rich_weighted (hb : LineBound P B) (j : ℕ) :
    (Rich.richPairs P (j+1)).card * harmonic j ≤
    9 * B * (P.card : ℝ) + (1152 * (P.card : ℝ)^2) * (harmonic j)^2 := by
  have hh : ((j:ℝ)+1) * (Rich.richPairs P (j+1)).card ≤
      9*((j:ℝ)+1)*B*P.card + 1152*(P.card:ℝ)^2 := by
    exact_mod_cast Rich.richPairs_size hb (Nat.succ_pos j)
  have hs : 9*((j:ℝ)+1)*B*P.card ≤ (9*B*(P.card:ℝ))*((j:ℝ)+1)^2 := by
    have h : (j:ℝ)+1 ≤ ((j:ℝ)+1)^2 := by nlinarith [Nat.cast_nonneg (α:=ℝ) j]
    linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ 9*B*(P.card:ℝ) by positivity)]
  unfold harmonic
  field_simp
  linarith only [hs,hh]

theorem log_occupancy (hb : LineBound P B) (hB : B^2 ≤ P.card)
    (hc : ∀ e ∈ P.offDiag, e.1.re ≠ e.2.re) :
    (∑ e ∈ P.offDiag, Real.log (Rich.occupancy P e.1 e.2)) ≤ 2313 * (P.card:ℝ)^2 := by
  calc
    _ ≤ ∑ e ∈ P.offDiag, ∑ j ∈ range B,
        if j+1 ≤ Rich.occupancy P e.1 e.2 then harmonic j else 0 :=
      sum_le_sum fun e he => log_layers ((Rich.occupancy_link P (hc e he)).trans
        (Rich.link_size hb ..))
    _ ≤ ∑ j ∈ range B, (9 * B * (P.card : ℝ) + (1152 * (P.card : ℝ)^2) * (harmonic j)^2) := by
      rw [sum_comm]
      apply sum_le_sum
      intro j _
      rw [←sum_filter,sum_const,nsmul_eq_mul]
      exact rich_weighted hb j
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum]
      have ht : (∑ j ∈ range B, (harmonic j)^2) ≤ 2 :=
        (harmonic_sq_sum B).trans (sub_le_self _ (by have := harmonic_pos B; positivity))
      have hu : (B:ℝ)^2 ≤ P.card := by exact_mod_cast hB
      rw [card_range]
      linarith only [mul_le_mul_of_nonneg_left ht (sq_nonneg (P.card:ℝ)),
        mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg P.card)]

end Directions.BandGap.Lift.Polar
