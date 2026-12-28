module

public import Directions.Rotation.Kinetic27Speed

/-!
# Pointwise Lipschitz bounds via upper and lower envelopes
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace Directions.Kinetic

open Slab Trace Filter
open scoped Topology

variable {σ : Measure ℝ} {f g h : ℝ → ℝ} {x y C d e B : ℝ}

/-- An arbitrary scalar function touching differentiable upper and lower
bounds has a derivative. The two bounds necessarily have the same slope. -/
theorem touching_deriv (hl : ∀ y, g y ≤ f y) (hu : ∀ y, f y ≤ h y)
    (he : g x = f x) (he' : f x = h x)
    (hg : HasDerivAt g d x) (hh : HasDerivAt h e x) : HasDerivAt f d x := by
  have hmin : IsLocalMin (fun y => h y - g y) x := by
    apply Eventually.of_forall
    intro y
    change h x - g x ≤ h y - g y
    linarith only [he,he',hl y,hu y]
  obtain rfl : e = d := sub_eq_zero.mp (hmin.hasDerivAt_eq_zero (hh.fun_sub hg))
  rw [hasDerivAt_iff_tendsto_slope_zero] at hg hh ⊢
  have hl' := hg.min hh
  have hu' := hg.max hh
  rw [min_self] at hl'
  rw [max_self] at hu'
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hl' hu'
  · intro t
    dsimp only
    rw [smul_eq_mul,smul_eq_mul,smul_eq_mul,he,← he']
    rcases le_total 0 t⁻¹ with ht|ht
    · exact min_le_of_left_le (mul_le_mul_of_nonneg_left (sub_le_sub_right (hl _) _) ht)
    exact min_le_of_right_le (mul_le_mul_of_nonpos_left (sub_le_sub_right (hu _) _) ht)
  · intro t
    dsimp only
    rw [smul_eq_mul,smul_eq_mul,smul_eq_mul,he,← he']
    rcases le_total 0 t⁻¹ with ht|ht
    · exact le_max_of_le_right (mul_le_mul_of_nonneg_left (sub_le_sub_right (hu _) _) ht)
    exact le_max_of_le_left (mul_le_mul_of_nonpos_left (sub_le_sub_right (hl _) _) ht)

def upperEnvelope (σ : Measure ℝ) (C : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  ⨆ y, f y - C*|lineCDF σ y - lineCDF σ x|

theorem upper_bdd (σ : Measure ℝ) (hc : 0 ≤ C) (hb : ∀ y, f y ≤ B) (x : ℝ) :
    BddAbove (range (fun y => f y - C*|lineCDF σ y - lineCDF σ x|)) := by
  refine ⟨B,?_⟩
  rintro _ ⟨y,rfl⟩
  exact (sub_le_self _ (mul_nonneg hc (abs_nonneg _))).trans (hb y)

theorem upper_le (σ : Measure ℝ) (hc : 0 ≤ C) (hb : ∀ y, f y ≤ B) (x : ℝ) :
    f x ≤ upperEnvelope σ C f x := by
  have h : f x - C*|lineCDF σ x-lineCDF σ x| ≤ upperEnvelope σ C f x :=
    le_ciSup (upper_bdd σ hc hb x) x
  rwa [sub_self,abs_zero,mul_zero,sub_zero] at h

theorem upper_touch (hc : 0 ≤ C) (hb : ∀ y, f y ≤ B)
    (h : ∀ y, |f y - f x| ≤ C*|lineCDF σ y - lineCDF σ x|) :
    upperEnvelope σ C f x = f x := by
  apply le_antisymm _ (upper_le σ hc hb x)
  apply ciSup_le
  intro y
  linarith only [(abs_le.mp (h y)).2]

theorem upper_incr (σ : Measure ℝ) (hc : 0 ≤ C) (hb : ∀ y, f y ≤ B) (x y : ℝ) :
    upperEnvelope σ C f y - upperEnvelope σ C f x ≤ C * |lineCDF σ y - lineCDF σ x| := by
  rw [sub_le_iff_le_add]
  apply ciSup_le
  intro t
  have h : f t - C*|lineCDF σ t - lineCDF σ x| ≤ upperEnvelope σ C f x :=
    le_ciSup (upper_bdd σ hc hb x) t
  linarith only [h, mul_le_mul_of_nonneg_left
    (abs_sub_le (lineCDF σ t) (lineCDF σ y) (lineCDF σ x)) hc]

theorem upper_control (σ : Measure ℝ) [IsFiniteMeasure σ]
    (hc : 0 ≤ C) (hb : ∀ y, f y ≤ B) :
    Controlled σ C (upperEnvelope σ C f) := by
  refine ⟨hc,fun s t hst => ?_⟩
  have h₁ := upper_incr σ hc hb s t
  have h₂ := upper_incr σ hc hb t s
  rw [abs_sub_comm] at h₂
  rw [abs_of_nonneg (sub_nonneg.mpr (lineCDF_mono σ hst))] at h₁ h₂
  exact abs_sub_le_iff.mpr ⟨h₁,h₂⟩

theorem pointwise_differentiable [IsFiniteMeasure σ] (ha : σ ≪ volume)
    (hb : ∀ y, |f y| ≤ B) :
    ∀ᵐ x : ℝ, (∃ C : ℝ, ∀ y, |f y - f x| ≤ C*|lineCDF σ y - lineCDF σ x|) →
      HasDerivAt f (deriv f x) x := by
  have hu (y : ℝ) : f y ≤ B := (abs_le'.mp (hb y)).1
  have hl (y : ℝ) : -f y ≤ B := (abs_le'.mp (hb y)).2
  have u (n : ℕ) := (upper_control σ (Nat.cast_nonneg (α := ℝ) n) hu).differentiable ha
  have l (n : ℕ) := (upper_control σ (Nat.cast_nonneg (α := ℝ) n) hl).differentiable ha
  filter_upwards [ae_all_iff.mpr u,ae_all_iff.mpr l] with x hx hy
  rintro ⟨C,hC⟩
  obtain ⟨n,hn⟩ := exists_nat_gt C
  have hn' : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have h₁ (y : ℝ) : |f y-f x| ≤ n*|lineCDF σ y - lineCDF σ x| :=
    (hC y).trans (mul_le_mul_of_nonneg_right hn.le (abs_nonneg _))
  have h₂ (y : ℝ) : |-f y- -f x| ≤ n*|lineCDF σ y - lineCDF σ x| := by
    rw [neg_sub_neg,abs_sub_comm]
    exact h₁ y
  have h₃ (y : ℝ) : -upperEnvelope σ n (fun z => -f z) y ≤ f y :=
    neg_le.mp (upper_le σ hn' hl y)
  have h₄ : -upperEnvelope σ n (fun z => -f z) x = f x := by
    rw [upper_touch hn' hl h₂,neg_neg]
  exact (touching_deriv h₃ (upper_le σ hn' hu) h₄ (upper_touch hn' hu h₁).symm
    (hy n).fun_neg (hx n)).differentiableAt.hasDerivAt

end Directions.Kinetic
