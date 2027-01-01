/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Separate.CGSeparateClasses

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Separate

/-! A finite two-component tradeoff. The multiplier need only have
independent powers through the discount horizon. -/

open Real Fibres Sharp

variable {q : ℂ} {A : Finset ℂ} {θ δ : ℝ} {d i : ℕ}

theorem finite (hq : q≠0) (hf : FreeTo q d) (hi : i<d) (ht : 0<θ)
    (hδ : 0<δ) (hc : log A.card≤((i:ℝ)+1)*δ) :
    ((A.card:ℝ)-dilate A q)*(1+log θ-δ) ≤
      (dilate A q:ℝ)*(log A.card+log ((i:ℝ)+1))+θ*translate A := by
  obtain ⟨h,hh⟩ := heights hq hf hi
    (show interior A q ⊆ A from filter_subset ..) hδ hc
  exact component hq hh ht

theorem optimal (hq : q≠0) (hf : FreeTo q d) (hi : i<d)
    (hδ : 0<δ) (hc : log A.card≤((i:ℝ)+1)*δ) (he : dilate A q<A.card) :
    let v := (A.card:ℝ)-dilate A q
    v*(log (v/translate A)-δ) ≤ (dilate A q:ℝ)*(log A.card+log ((i:ℝ)+1)) := by
  let v := (A.card:ℝ)-dilate A q
  have hv : 0<v := sub_pos.mpr (Nat.cast_lt.mpr he)
  have hp : 0<translate A := step_positive (A:=A) (card_pos.mp (by omega))
    ⟨fun _ _ h => add_right_cancel h,le_rfl⟩
  have hp' := Nat.cast_pos (α:=ℝ) |>.mpr hp
  have hh := finite hq hf hi (show 0<v/translate A by positivity) hδ hc
  rw [div_mul_cancel₀ _ hp'.ne'] at hh
  change v*(1+log (v/translate A)-δ) ≤ _+v at hh
  change v*(log (v/translate A)-δ) ≤ _
  linarith only [hh]

def depth (L : ℝ) := ⌈L^2⌉₊

theorem depth_bounds {L : ℝ} (hl : 2≤L) :
    L≤((depth L:ℝ)+1)*(1/L) ∧ log ((depth L:ℝ)+1)≤3*log L := by
  have hp : 0<L := by linarith
  have hh : L^2≤(depth L:ℝ) := Nat.le_ceil _
  have ht : (depth L:ℝ)<L^2+1 := Nat.ceil_lt_add_one (by positivity)
  constructor
  · field_simp
    linarith
  have h : (depth L:ℝ)+1≤L^3 := by
    nlinarith [mul_le_mul_of_nonneg_left hl (show 0≤L^2 by positivity)]
  have hu := log_le_log (by positivity) h
  rw [log_pow] at hu
  norm_num at hu
  exact hu

theorem tradeoff (hq : q≠0) (hf : FreeTo q (depth (log A.card)+1)) (ht : 0<θ)
    (hl : 2≤log A.card) :
    let L := log A.card
    ((A.card:ℝ)-dilate A q)*(1+log θ-1/L) ≤
      (dilate A q:ℝ)*(L+3*log L)+θ*translate A := by
  obtain ⟨h₁,h₂⟩ := depth_bounds hl
  have hh : 0<log A.card := by linarith
  exact (finite hq hf (Nat.lt_succ_self _) ht (by positivity) h₁).trans
    (add_le_add_left (mul_le_mul_of_nonneg_left (add_le_add_right h₂ _) (by positivity)) _)

theorem free_tradeoff (hq : Transcendental ℚ q) (ht : 0<θ) (hl : 2≤log A.card) :
    let L := log A.card
    ((A.card:ℝ)-dilate A q)*(1+log θ-1/L) ≤
      (dilate A q:ℝ)*(L+3*log L)+θ*translate A :=
  tradeoff (fun h => hq (h.symm ▸ isAlgebraic_zero)) (of_transcendental hq _) ht hl

end Directions.Critical.ComplexGap.Separate
