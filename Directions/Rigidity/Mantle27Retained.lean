module

public import Directions.Rigidity.Mantle27Cost

/-!
# Exact proportions with a retained denominator mask
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle

open Plex
variable {μ : Measure ℂ} [IsFiniteMeasure μ] {A D S T : Set ℂ} {s b L B H K ε r : ℝ}
  {f g : ℂ → ℝ} {u v : ℝ → ℝ} {F : ℂ → ℂ}
variable {R : ℝ} {p : Polynomial ℝ} {ν ω : Measure ℝ} [IsFiniteMeasure ν] [IsFiniteMeasure ω]
variable {P : (ℂ → ℝ) → (ℂ → ℝ) → ℝ}

def RetainedCut (μ : Measure ℂ) (s : ℝ) (P : (ℂ → ℝ) → (ℂ → ℝ) → ℝ)
    (L r : ℝ) (S T D : Set ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → NullBound (coordMask μ s D) ε →
    ∃ f, Fraction μ f ∧ f ≤ᵐ[μ] mark (S ∪ T) ∧
      Projects (μ.restrict (S ∪ T)) (realCoord s) f (fun _ => r) ∧
      cutCost P f (mark D) (mark (S ∪ T)) ≤ cutBudget μ P L r S T + 20*L*ε

theorem RealCut.adjust {M Q : ℝ}
    (h : RealCut μ (mark A) (mark D) (r*μ.real A) F s P Q)
    (hA : MeasurableSet A) (hD : MeasurableSet D) (ha : A ⊆ D)
    (hr : r ∈ Icc (0:ℝ) 1) (hP : AngularForm μ P L)
    (hs : Surface μ (logDistance (project s)) (mark A) (mark D) (externalAt F s))
    (hh : LogBound (coordMask μ s D) M) (hF : FieldFit μ s A F R p)
    (hw : ∀ u : ℝ → ℝ, Fraction (coordMask μ s A) u →
      (∫ x, u x ∂coordMask μ s A) = r*(coordMask μ s A).real univ →
      Maximizes (coordMask μ s A)
        (externalField R p (background (coordMask μ s (D \ A)) (coordMask μ s A))) u →
      (∫ x, |u x-r| ∂coordMask μ s A) ≤ 5*ε) :
    ∃ g, Fraction μ g ∧ g ≤ᵐ[μ] mark A ∧
      Projects (μ.restrict A) (realCoord s) g (fun _ => r) ∧
      cutCost P g (mark D) (mark A) ≤ Q + 20*L*ε := by
  obtain ⟨f,hf,hm,hb⟩ := h
  obtain ⟨u,hu,ht⟩ := (hf.fraction.restrict A).projects (realCoord_continuous s).measurable
  have hu₀ : (∫ x, u x ∂coordMask μ s A) = r*(coordMask μ s A).real univ := by
    rw [coordMask_size]
    exact ht.mass.symm.trans (hf.restrict_mass hA)
  have hm' := ht.push_max hA hD ha hf hu hs hh hF hm
  have h₀ := hw u hu hu₀ hm'
  have hc : Fraction (coordMask μ s A) (fun _ => r) :=
    ⟨measurable_const,ae_of_all _ fun _ => hr⟩
  obtain ⟨g,hg,hg',hz,he⟩ := ht.adjust_supported hA hf hu hc
  refine ⟨g,hg,hg',hz,?_⟩
  have h₁ := abs_le.mp (hP.cost_lip hf.fraction hg (fraction_mark hD) (fraction_mark hA)
    (he.trans_le h₀))
  change cutCost P f (mark D) (mark A) ≤ Q at hb
  linarith only [h₁.2,hb]

end Directions.Mantle
