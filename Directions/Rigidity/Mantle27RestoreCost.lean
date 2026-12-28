module

public import Directions.Rigidity.Mantle27Restore

/-!
# The angular cost of filling a deleted set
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

theorem mark_restore_gap (A C : Set ℂ) (x) :
    |mark A x-mark (A \ C) x| ≤ mark C x := by
  by_cases ha : x ∈ A <;> by_cases hc : x ∈ C <;> simp [mark,ha,hc]

theorem mark_complement_gap (C : Set ℂ) (x) :
    |1-mark Cᶜ x| ≤ mark C x := by
  by_cases hc : x ∈ C <;> simp [mark,hc]

omit [IsFiniteMeasure μ] in
theorem AngularForm.restore_cost (h : AngularForm μ P L)
    (hA : MeasurableSet A) (hC : MeasurableSet C)
    (hf : Fraction μ f) (he : f ≤ᵐ[μ] mark (A \ C)) (hr : r ∈ Icc (0:ℝ) 1) :
    cutCost P (restored A C r f) (fun _ => 1) (mark A) ≤
      cutCost P f (mark Cᶜ) (mark (A \ C)) + 6*P (mark C) (fun _ => 1) := by
  have h₀ := fraction_one μ
  have ha := fraction_mark (μ := μ) hA
  have hb := fraction_mark (μ := μ) (hA.diff hC)
  have hd := fraction_mark (μ := μ) hC.compl
  have hg := (restored_valid hA hC hf hr).1
  have h₁ := (abs_le.mp (h.sparse h₀ hd hf hC (ae_of_all _ (mark_complement_gap C)))).2
  have h₂ := (abs_le.mp (h.sparse ha hb hf hC (ae_of_all _ (mark_restore_gap A C)))).2
  rw [h.symmetric _ _ h₀ hf,h.symmetric _ _ hd hf] at h₁
  rw [h.symmetric _ _ ha hf,h.symmetric _ _ hb hf] at h₂
  refine (h.moveCost hf hg h₀ ha (fun _ hv =>
    h.mono_pair (hg.absDiff hf) (fraction_mark hC) hv h₀
      (restored_gap hf he hr) (fraction_le_one hv)) h₁ h₂).trans_eq ?_
  ring

theorem RetainedCut.restore (hh : RetainedCut μ s P L r (S \ C) (T \ C) Cᶜ)
    (h : AngularForm μ P L) (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hC : MeasurableSet C) (hr : r ∈ Icc (0:ℝ) 1)
    (he : 0 < ε) (hn : NullBound (coordMask μ s Cᶜ) ε)
    (hz : P (mark C) (fun _ => 1) ≤ L*ε) :
    ∃ g, Fraction μ g ∧ g ≤ᵐ[μ] mark (S ∪ T) ∧
      Projects (μ.restrict (S ∪ T)) (realCoord s) g (fun _ => r) ∧
      cutCost P g (fun _ => 1) (mark (S ∪ T)) ≤ cutBudget μ P L r S T + 26*L*ε := by
  obtain ⟨f,hf,hf',hu,hv⟩ := hh ε he hn
  have heq : S \ C ∪ T \ C = (S ∪ T) \ C := by ext; simp; tauto
  change cutCost P f (mark Cᶜ) (mark ((S \ C) ∪ (T \ C))) ≤ _ at hv
  rw [heq] at hf' hu hv
  have ha := hS.union hT
  have hg := restored_valid ha hC hf hr
  refine ⟨_,hg.1,hg.2,hu.restore ha hC hf hr,?_⟩
  have hb := h.budget_mono hr.1 (hS.diff hC) (hT.diff hC) hS hT sdiff_subset sdiff_subset
  linarith only [h.restore_cost ha hC hf hf' hr,hv,hb,hz]

end Directions.Mantle
