module

public import Directions.Reduction.SlabPush
public import Mathlib.MeasureTheory.Measure.SubFinite

/-!
# A variational obstruction requiring no choice of a maximizing submeasure
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Slab

open scoped Classical Pointwise
variable {m t x q a b d z : ℝ}

open MeasureTheory
variable {μ ν γ α β : Measure ℝ}
variable {f g : ℝ → ℝ}

theorem split_submeasure [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure α]
    (h : α ≤ μ + ν) :
    ∃ p n u v : Measure ℝ, IsFiniteMeasure p ∧ IsFiniteMeasure n ∧
      IsFiniteMeasure u ∧ IsFiniteMeasure v ∧ μ = p + u ∧ ν = n + v ∧
      α = p + n ∧ μ + ν - α = u + v := by
  let p := α - ν
  let n := α - p
  have h₁ : p ≤ μ := Measure.sub_le_of_le_add h
  have h₂ : n ≤ ν := Measure.sub_le_of_le_add (by
    rw [add_comm]
    exact Measure.sub_le_iff_le_add.mp (le_refl p))
  have he : α = p + n := by
    rw [add_comm, show n = α - p from rfl, Measure.sub_add_cancel_of_le
      (show p ≤ α from Measure.sub_le)]
  have hp : μ = p + (μ - p) := by rw [add_comm, Measure.sub_add_cancel_of_le h₁]
  have hn : ν = n + (ν - n) := by rw [add_comm, Measure.sub_add_cancel_of_le h₂]
  refine ⟨p, n, μ - p, ν - n, inferInstance, inferInstance, inferInstance, inferInstance,
    hp, hn, he, ?_⟩
  have he' : μ + ν = (μ - p + (ν - n)) + α := by
    rw [he, add_add_add_comm (μ - p) (ν - n) p n,
      Measure.sub_add_cancel_of_le h₁, Measure.sub_add_cancel_of_le h₂]
  rw [he', Measure.add_sub_cancel]

/-- All submeasures of the given mass give a strict inequality in the wrong direction. -/
def Fails (γ p n : Measure ℝ) (t : ℝ) : Prop :=
  ∀ α : Measure ℝ, α ≤ p + n → mass α = t →
    3 / 2 * t + (energy p p + energy n n) / 2 <
    energy α γ + energy α (p + n - α)

theorem violation [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : ¬TestPair γ μ ν) :
    ∃ t : ℝ, 0 < t ∧ t < mass μ + mass ν ∧ Fails γ μ ν t := by
  by_contra! hh
  apply h
  intro t ht ht'
  have hf : ¬Fails γ μ ν t := hh t ht ht'
  unfold Fails at hf
  push Not at hf
  obtain ⟨α, hα, hm, he⟩ := hf
  have : IsFiniteMeasure α := isFiniteMeasure_of_le (μ + ν) hα
  obtain ⟨p, n, u, v, ip, inn, iu, iv, h₁, h₂, h₃, h₄⟩ := split_submeasure hα
  rw [h₄, h₃] at he
  exact ⟨p, n, u, v, ip, inn, iu, iv, h₁, h₂, h₃ ▸ hm, he⟩

end Slab

end Directions
