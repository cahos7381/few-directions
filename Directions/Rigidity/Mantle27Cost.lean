module

public import Directions.Rigidity.Mantle27AngleForm

/-!
# The angular cut and its change under density adjustment
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {P : (X → ℝ) → (X → ℝ) → ℝ} {L C e : ℝ} {f g w v : X → ℝ} {A D S T : Set X}

def cutCost (P : (X → ℝ) → (X → ℝ) → ℝ) (f D A : X → ℝ) :=
  P f D + P f A - P f f

def cutBudget (μ : Measure X) (P : (X → ℝ) → (X → ℝ) → ℝ) (L r : ℝ) (S T : Set X) :=
  r * μ.real (S ∪ T) * L + (1/2)*(P (mark S) (mark S) + P (mark T) (mark T))

def ProportionalCut (μ : Measure ℂ) (s : ℝ) (P : (ℂ → ℝ) → (ℂ → ℝ) → ℝ)
    (L r : ℝ) (S T : Set ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ f, Fraction μ f ∧ f ≤ᵐ[μ] mark (S ∪ T) ∧
    Projects (μ.restrict (S ∪ T)) (realCoord s) f (fun _ => r) ∧
    cutCost P f (fun _ => 1) (mark (S ∪ T)) ≤ cutBudget μ P L r S T + ε

omit [IsFiniteMeasure μ] in
theorem AngularForm.gapLeft (h : AngularForm μ P L)
    (hf : Fraction μ f) (hg : Fraction μ g) (hw : Fraction μ w) :
    |P f w-P g w| ≤ P (fun x => |f x-g x|) w := by
  rw [h.symmetric f w hf hw,h.symmetric g w hg hw,h.symmetric _ _ (hf.absDiff hg) hw]
  exact h.gap hw hf hg

omit [IsFiniteMeasure μ] in
theorem AngularForm.cost_gap (h : AngularForm μ P L)
    (hf : Fraction μ f) (hg : Fraction μ g) (hw : Fraction μ w) (hv : Fraction μ v)
    (he : ∀ a, Fraction μ a → P (fun x => |g x-f x|) a ≤ e) :
    |cutCost P g w v - cutCost P f w v| ≤ 4*e := by
  have h₁ := abs_le.mp ((h.gapLeft hg hf hw).trans (he _ hw))
  have h₂ := abs_le.mp ((h.gapLeft hg hf hv).trans (he _ hv))
  have h₃ := abs_le.mp ((h.gapLeft hg hf hg).trans (he _ hg))
  have h₄ := abs_le.mp ((h.gapLeft hg hf hf).trans (he _ hf))
  rw [h.symmetric g f hg hf] at h₄
  rw [cutCost,cutCost,abs_le]
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2,h₄.1,h₄.2]

omit [IsFiniteMeasure μ] in
theorem AngularForm.cost_lip (h : AngularForm μ P L)
    (hf : Fraction μ f) (hg : Fraction μ g) (hw : Fraction μ w) (hv : Fraction μ v)
    (he : (∫ x, |g x-f x| ∂μ) ≤ e) :
    |cutCost P g w v - cutCost P f w v| ≤ 4*(L*e) :=
  h.cost_gap hf hg hw hv (fun _ hh => (h.bound _ _ (hg.absDiff hf) hh).trans
    (mul_le_mul_of_nonneg_left he h.nonneg))

end Directions.Mantle
