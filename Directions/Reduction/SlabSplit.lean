module

public import Directions.Reduction.SlabCut

/-!
# A single family of variational inequalities on arbitrary pairs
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

/-- The same inequality is tested on the full pair and on fixed equal tails.
The selected part has mass t. Each side may have a different selected fraction. -/
def TestPair (γ p n : Measure ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → t < mass p + mass n →
    ∃ μ ν α β : Measure ℝ, IsFiniteMeasure μ ∧ IsFiniteMeasure ν ∧
      IsFiniteMeasure α ∧ IsFiniteMeasure β ∧ p = μ + α ∧ n = ν + β ∧
      mass (μ + ν) = t ∧
      energy (μ + ν) γ + energy (μ + ν) (α + β) ≤ 3 / 2 * t +
        (energy p p + energy n n) / 2

theorem energy_comm [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμ : Bounded μ) (hν : Bounded ν) :
    energy μ ν = energy ν μ := by
  have hi : Integrable (Function.uncurry (fun x y : ℝ => |x - y|)) (μ.prod ν) :=
    (((moment_integrable hμ).comp_fst ν).sub ((moment_integrable hν).comp_snd μ)).abs
  unfold energy value
  rw [integral_integral_swap hi]
  simp_rw [abs_sub_comm]

theorem remainder [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμ : Bounded μ) (hν : Bounded ν) :
    energy (μ + ν) (μ + ν) - energy ν ν =
    energy μ (μ + ν) + energy μ ν := by
  rw [energy_add_first hμ hν (bounded_sum hμ hν), energy_add_second hν hμ hν,
    energy_comm hν hμ]
  ring

theorem full_cut [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hγ : Bounded γ) (hm : mass γ = 1) (he : γ = μ + ν) (h : TestPair γ μ ν)
    (ht : 0 < t) (ht' : t < 1) : Cut γ μ ν t := by
  have hh : t < mass μ + mass ν := by rwa [← mass_add, ← he, hm]
  obtain ⟨p, n, u, v, ip, inn, iu, iv, rfl, rfl, hv, hs⟩ := h t ht hh
  have hq : γ = p + n + (u + v) := by rw [he, add_add_add_comm]
  have hr : energy γ γ - energy (u + v) (u + v) =
      energy (p + n) γ + energy (p + n) (u + v) := by
    rw [hq] at hγ ⊢
    exact remainder (within_sum.mp hγ).1 (within_sum.mp hγ).2
  refine ⟨u + v, inferInstance, hq.symm ▸ Measure.le_add_left le_rfl, ?_, hr.le.trans hs⟩
  rw [hq, mass_add, hv] at hm
  linarith

theorem tails_cut [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hp : Within μ a (3 / 2)) (hn : Within ν (-3 / 2) (-b))
    (hp' : mass μ = m / 2) (hn' : mass ν = m / 2)
    (h : TestPair γ μ ν) (ht : 0 < t) (ht' : t < m) : Selection γ a b m t := by
  obtain ⟨p, n, u, v, ip, inn, iu, iv, rfl, rfl, hv, hs⟩ := h t ht (by linarith)
  exact ⟨p, n, u, v, ip, inn, iu, iv, hp, hn, hp', hn', hv, hs⟩

end Slab

end Directions
