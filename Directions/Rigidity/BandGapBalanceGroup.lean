module

public import Directions.Rigidity.BandGapBalanceStep

/-!
# Composing two reflected scalings gives one side-preserving scaling
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter
open scoped Topology ENNReal

variable {γ : Measure ℝ} {v w r s t u β c : ℝ}

variable {x y z a b : ℝ} {m g : ℝ → ℝ}

theorem side_zero (g : ℝ → ℝ) : SameSide g 0 := by
  simp [SameSide]

theorem side_add (hx : SameSide g x) (hy : SameSide g y) : SameSide g (x+y) := by
  unfold SameSide at *
  have ht := (hx.comp (radius_change (Real.exp_pos y))).add hy
  rw [zero_add] at ht
  refine ht.congr' (Eventually.of_forall fun r => ?_)
  simp only [Function.comp_apply, Real.exp_add, mul_assoc]
  ring

theorem side_neg (hx : SameSide g x) : SameSide g (-x) := by
  unfold SameSide at *
  have ht := (hx.comp (radius_change (Real.exp_pos (-x)))).neg
  rw [neg_zero] at ht
  refine ht.congr' (Eventually.of_forall fun r => ?_)
  simp only [Function.comp_apply, Real.exp_neg, mul_inv_cancel_left₀ (Real.exp_pos x).ne', neg_sub]

theorem double_flip (hx : FlipSide g x) (hy : FlipSide g y) : SameSide g (x-y) := by
  unfold FlipSide at *
  have ht := (hx.sub hy).comp (radius_change (Real.exp_pos (-y)))
  rw [sub_self] at ht
  refine ht.congr' (Eventually.of_forall fun r => ?_)
  simp only [Function.comp_apply, sub_eq_add_neg x y, Real.exp_add, Real.exp_neg,
    mul_assoc, mul_inv_cancel_left₀ (Real.exp_pos y).ne']
  ring

def scaleGroup (hm : PositiveNear m) (g : ℝ → ℝ) : AddSubgroup ℝ where
  carrier := {x | (∃ a, Scale m x a) ∧ SameSide g x}
  zero_mem' := ⟨⟨0, scale_zero hm⟩,side_zero _⟩
  add_mem' := by
    rintro x y ⟨⟨a,ha⟩,hx⟩ ⟨⟨b,hb⟩,hy⟩
    exact ⟨⟨a+b,scale_add hm ha hb⟩,side_add hx hy⟩
  neg_mem' := by
    rintro x ⟨⟨a,ha⟩,hx⟩
    exact ⟨⟨-a,scale_neg ha⟩,side_neg hx⟩

def Reflections (m g : ℝ → ℝ) := {x | (∃ a, Scale m x a) ∧ FlipSide g x}

theorem difference_in_group (hm : PositiveNear m)
    (hx : x ∈ Reflections m g) (hy : y ∈ Reflections m g) :
    x-y ∈ scaleGroup hm g := by
  obtain ⟨⟨a,ha⟩,hx⟩ := hx
  obtain ⟨⟨b,hb⟩,hy⟩ := hy
  exact ⟨⟨_,scale_add hm ha (scale_neg hb)⟩, double_flip hx hy⟩

end BandGap

end Directions
