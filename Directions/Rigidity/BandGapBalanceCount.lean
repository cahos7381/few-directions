module

public import Directions.Reduction.BandGapAngularExtract
public import Mathlib.Topology.Order.Monotone

/-!
# Countably many centers can satisfy an incompatible two-center test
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

/-- If two different centers cannot each pass a local test at their common
distance, only countably many centers pass at every sufficiently small radius. -/
theorem opposed_countable (F : ℝ → ℝ → Prop)
    (h : ∀ x y : ℝ, x < y → F x (y-x) → F y (y-x) → False) :
    {x | ∀ᶠ r in 𝓝[>] (0:ℝ), F x r}.Countable := by
  let S := {x | ∀ᶠ r in 𝓝[>] (0:ℝ), F x r}
  have hl (x : S) :
      ∃ a b : ℚ, (a:ℝ) < x.val ∧ x.val < (b:ℝ) ∧
      ∀ r : ℝ, 0 < r → r < (b:ℝ) - a → F x.val r := by
    obtain ⟨δ,hδ,hd⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp x.property
    change 0 < δ at hδ
    obtain ⟨a,ha,ha'⟩ := exists_rat_btwn (show x.val - δ/2 < x.val by linarith)
    obtain ⟨b,hb,hb'⟩ := exists_rat_btwn (show x.val < x.val + δ/2 by linarith)
    exact ⟨a,b,ha',hb,fun r hr hr' => hd (show r ∈ Set.Ioo 0 δ from ⟨hr,by linarith⟩)⟩
  choose a b ha hb hf using hl
  have hd (x y : S) (h₁ : a x = a y) (h₂ : b x = b y) (hlt : x.val < y.val) : False := by
    have hw := hb y
    rw [← h₂] at hw
    have hr : y.val-x.val < (b x:ℝ) - a x := by linarith [ha x]
    apply h _ _ hlt (hf x _ (sub_pos.mpr hlt) hr)
    rw [h₁,h₂] at hr
    exact hf y _ (sub_pos.mpr hlt) hr
  apply Set.countable_coe_iff.mp
  refine Function.Injective.countable (f := fun x : S => (a x,b x)) ?_
  intro x y he
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
  rcases lt_trichotomy x.val y.val with hlt|he|hgt
  · exact (hd x y h₁ h₂ hlt).elim
  · exact Subtype.ext he
  exact (hd y x h₁.symm h₂.symm hgt).elim

end BandGap

end Directions
