module

public import Directions.Rigidity.Mantle27DenseMask

/-!
# The projected optimization problem as a measurable function of the chart
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle


open Plex Real
variable {μ : Measure ℂ} [IsFiniteMeasure μ] {σ : Measure ℝ} [IsFiniteMeasure σ]
  {s h L B : ℝ} {p q z w : ℂ}
variable {A D f g : ℂ → ℝ} {b : ℝ} {F : ℂ → ℂ} {r : ℕ → ℂ → ℝ}

structure Landscape (μ : Measure ℂ) (A D : ℂ → ℝ) (b B : ℝ) (F : ℂ → ℂ)
    (r : ℕ → ℂ → ℝ) : Prop where
  law : PointLaw μ B
  active : Fraction μ A
  retained : Fraction μ D
  field : Continuous F
  tests : DenseMask μ A b r

def externalAt (F : ℂ → ℂ) (z x : ℂ) := (F (project z x)).re

def projectedScore (μ : Measure ℂ) (A D : ℂ → ℝ) (F : ℂ → ℂ) (z : ℂ) :=
  heightAt μ (logDistance (project z)) A D (externalAt F z)

def landscapeValue (μ : Measure ℂ) (A D : ℂ → ℝ) (F : ℂ → ℂ)
    (r : ℕ → ℂ → ℝ) (z : ℂ) :=
  chosenValue μ (logDistance (project z)) A D (externalAt F z) r

def liftedValue (μ : Measure ℂ) (A D : ℂ → ℝ) (F : ℂ → ℂ) (r : ℕ → ℂ → ℝ) (s h : ℝ) :=
  landscapeValue μ A D F r (liftZ s h)

theorem projectedScore_measurable (ha : Fraction μ A) (hd : Fraction μ D)
    (hc : Continuous F) (hf : Fraction μ f) :
    Measurable (fun z => projectedScore μ A D F z f) := by
  have h (g : ℂ → ℝ) (hg : Fraction μ g) :
      Measurable (fun z => interact μ (logDistance (project z)) f g) := by
    have hm : Measurable (Function.uncurry (fun z => pair (logDistance (project z)) f g)) := by
      unfold Function.uncurry pair logDistance project
      have := hg.measurable
      have := hf.measurable
      fun_prop
    exact hm.stronglyMeasurable.integral_prod_right.measurable
  have hm : Measurable (Function.uncurry (fun z x => externalAt F z x * f x)) := by
    unfold Function.uncurry externalAt project
    have := hf.measurable
    fun_prop
  exact (((h f hf).sub (h A ha)).sub (h D hd)).add
    hm.stronglyMeasurable.integral_prod_right.measurable

theorem Landscape.measurable (hl : Landscape μ A D b B F r) :
    Measurable (landscapeValue μ A D F r) :=
  Measurable.iSup fun i => projectedScore_measurable hl.active hl.retained hl.field
    (hl.tests.feasible i).fraction

theorem Landscape.lifted (hl : Landscape μ A D b B F r) :
    Measurable (Function.uncurry (liftedValue μ A D F r)) := by
  have hm : Measurable (Function.uncurry liftZ) := by
    unfold Function.uncurry liftZ
    fun_prop
  exact hl.measurable.comp hm

theorem Landscape.surface (hl : Landscape μ A D b B F r)
    (hi : Integrable (Function.uncurry (logDistance (project z))) (μ.prod μ)) :
    Surface μ (logDistance (project z)) A D (externalAt F z) := by
  refine ⟨hi,fun x y => ?_,hl.active,hl.retained,?_⟩
  · rw [logDistance,logDistance,norm_sub_rev]
  have h : Continuous (externalAt F z) :=
    Complex.continuous_re.comp (hl.field.comp (chart_continuous _))
  exact compact_test_integrable measurable_id (isCompact_closedBall 0 B)
    (hl.law.bounded.mono fun _ hx => by simpa) ⟨externalAt F z,h⟩

theorem Landscape.best (hl : Landscape μ A D b B F r)
    (hi : Integrable (Function.uncurry (logDistance (project z))) (μ.prod μ))
    (hf : Capped μ A b f) :
    projectedScore μ A D F z f ≤ landscapeValue μ A D F r z := by
  rw [landscapeValue,hl.tests.chosen_eq (hl.surface hi)]
  exact (hl.surface hi).best_le hf

theorem Landscape.winner (hl : Landscape μ A D b B F r)
    (hi : Integrable (Function.uncurry (logDistance (project z))) (μ.prod μ)) :
    ∃ f, Capped μ A b f ∧ projectedScore μ A D F z f = landscapeValue μ A D F r z := by
  rw [landscapeValue,hl.tests.chosen_eq (hl.surface hi)]
  exact (hl.surface hi).attains ⟨_,hl.tests.feasible 0⟩

end Directions.Mantle
