module

public import Directions.Rigidity.Mantle27FibreMove

/-!
# Perturbation of the angular budget under Borel approximation
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle

open Plex
variable {μ : Measure ℂ} [IsFiniteMeasure μ] {A D S T : Set ℂ} {s b L : ℝ}
  {f g : ℂ → ℝ} {u v : ℝ → ℝ} {F : ℂ → ℂ}
variable {C : Set ℂ} {r : ℝ}
variable {P : (ℂ → ℝ) → (ℂ → ℝ) → ℝ} {ε : ℝ}

open scoped symmDiff
variable {S' T' : Set ℂ}

theorem union_mass_gap (μ : Measure ℂ) [IsFiniteMeasure μ] (S T S' T' : Set ℂ) :
    μ.real ((S ∪ T) ∆ (S' ∪ T')) ≤ μ.real (S ∆ S') + μ.real (T ∆ T') := by
  apply le_trans _ (measureReal_union_le _ _)
  refine measureReal_mono ?_
  intro x hx
  simp only [mem_symmDiff,mem_union] at *
  tauto

theorem AngularForm.same_gap (h : AngularForm μ P L)
    (hs : MeasurableSet S) (hs' : MeasurableSet S') :
    P (mark S) (mark S) - P (mark S') (mark S') ≤ 2*(L*μ.real (S ∆ S')) := by
  have h₁ := (abs_le.mp (h.lip (fraction_mark hs) (fraction_mark hs)
    (fraction_mark hs') (mark_gap hs hs'))).2
  have h₂ := (abs_le.mp (h.lip (fraction_mark hs') (fraction_mark hs)
    (fraction_mark hs') (mark_gap hs hs'))).2
  rw [h.symmetric _ _ (fraction_mark hs') (fraction_mark hs)] at h₂
  linarith only [h₁,h₂]

theorem AngularForm.budget_gap (h : AngularForm μ P L)
    (hr : r ∈ Icc (0:ℝ) 1) (hs : MeasurableSet S) (ht : MeasurableSet T)
    (hs' : MeasurableSet S') (ht' : MeasurableSet T') :
    cutBudget μ P L r S T ≤ cutBudget μ P L r S' T' +
      2*L*(μ.real (S ∆ S') + μ.real (T ∆ T')) := by
  have hv := (fraction_one μ).set_gap (hs.union ht) (hs'.union ht')
  simp only [setIntegral_const,smul_eq_mul,mul_one,Real.dist_eq] at hv
  have hh := (abs_le.mp hv).2.trans (union_mass_gap _ _ _ _ _)
  have h₁ := (mul_le_mul_of_nonneg_left hh hr.1).trans
    (mul_le_of_le_one_left (add_nonneg measureReal_nonneg measureReal_nonneg) hr.2)
  unfold cutBudget
  linarith only [mul_le_mul_of_nonneg_right h₁ h.nonneg,h.same_gap hs hs',h.same_gap ht ht']

theorem AngularForm.move_bound (h : AngularForm μ P L)
    (hf : Fraction μ f) (hg : Fraction μ g)
    (ha : MeasurableSet A) (hd : MeasurableSet D)
    (he : (∫ x, |g x-f x| ∂μ) ≤ 2*μ.real (A ∆ D)) :
    cutCost P g (fun _ => 1) (mark D) ≤
      cutCost P f (fun _ => 1) (mark A) + 9*L*μ.real (A ∆ D) := by
  have h₂ := (abs_le.mp (h.lip hf (fraction_mark ha) (fraction_mark hd) (mark_gap ha hd))).1
  have h₃ : P f (mark D) - P f (mark A) ≤ L*μ.real (A ∆ D) := by linarith only [h₂]
  refine (h.moveCost hf hg (fraction_one μ) (fraction_mark hd) (fun _ hv =>
    (h.bound _ _ (hg.absDiff hf) hv).trans (mul_le_mul_of_nonneg_left he h.nonneg))
      (sub_nonpos.mpr le_rfl) h₃).trans_eq ?_
  ring

end Directions.Mantle
