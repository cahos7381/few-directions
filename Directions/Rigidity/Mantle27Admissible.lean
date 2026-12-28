module

public import Directions.Rigidity.Mantle27Retained

/-!
# Constant-density competitors and zero-mass masks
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

theorem capped_constant (μ : Measure ℂ) [IsFiniteMeasure μ] (hA : MeasurableSet A)
    (hr : r ∈ Icc (0:ℝ) 1) :
    ∃ f, Capped μ (mark A) (r*μ.real A) f := by
  have h : Fraction (μ.restrict A) (fun _ => r) := ⟨measurable_const,ae_of_all _ fun _ => hr⟩
  refine ⟨_,h.extend hA,h.extend_le hA,?_⟩
  rw [integral_indicator hA,setIntegral_const,smul_eq_mul,mul_comm]

omit [IsFiniteMeasure μ] in
theorem AngularForm.pos (h : AngularForm μ P L) (hf : Fraction μ f) (hg : Fraction μ g) :
    0 ≤ P f g := by
  obtain ⟨a,_,ha,he⟩ := h.positive f hf
  rw [he]
  exact integral_nonneg_of_ae ((ha.and hg.nonneg).mono fun _ hx => mul_nonneg hx.1 hx.2)

omit [IsFiniteMeasure μ] in
theorem AngularForm.zero (h : AngularForm μ P L) (hg : Fraction μ g) :
    P (fun _ => 0) g = 0 := by
  have hz : Fraction μ (fun _ => 0) := ⟨measurable_const,ae_of_all _ fun _ => ⟨le_rfl,zero_le_one⟩⟩
  exact le_antisymm (by simpa using h.bound _ _ hz hg) (h.pos hz hg)

theorem retainedCut_empty (h : AngularForm μ P L) (hS : MeasurableSet S)
    (hT : MeasurableSet T) (hD : MeasurableSet D) (he : μ.real (S ∪ T) = 0) :
    RetainedCut μ s P L r S T D := by
  have hh := (measureReal_eq_zero_iff (measure_ne_top μ _)).mp he
  have hz : Fraction μ (fun _ => 0) := ⟨measurable_const,ae_of_all _ fun _ => ⟨le_rfl,zero_le_one⟩⟩
  intro ε he' _
  refine ⟨_,hz,(fraction_mark (μ := μ) (hS.union hT)).nonneg,?_,?_⟩
  · intro u _ _
    simp [Measure.restrict_eq_zero.mpr hh]
  have h₁ := h.pos (fraction_mark hS) (fraction_mark hS)
  have h₂ := h.pos (fraction_mark hT) (fraction_mark hT)
  rw [cutCost,h.zero (fraction_mark hD),h.zero (fraction_mark (hS.union hT)),h.zero hz,
    cutBudget,he]
  linarith only [h₁,h₂,mul_nonneg h.nonneg he'.le]

def MaskPencil (μ : Measure ℂ) (σ : Measure ℝ) (S T D : Set ℂ)
    (r H R : ℝ) (U : Set ℝ) (a : ℝ) : Prop :=
  0 < μ.real (S ∪ T) → ∀ (p : Polynomial ℝ) (F : ℂ → ℂ), FieldVersion F H R p →
    ∀ x ∈ U, ∀ t ∈ Ioo (0:ℝ) a,
      Pencil (chargedValue μ (mark (S ∪ T)) (mark D) (r*μ.real (S ∪ T)) F
        (pencilCharge μ σ (r*μ.real (S ∪ T)) S T)) x t

end Directions.Mantle
