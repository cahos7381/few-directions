/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.DriftAverage

/-!
# Comparing particle time and column time on spatially invariant events
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank

open MeasureTheory Topology Function Average
variable {Ω : Type*}

namespace Flow

variable (P : Flow Ω)

variable {P} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {G : Ω → ℝ} {A : Set Ω} {C : ℝ}


theorem Stationary.conditional (h : P.Stationary μ) (hm : Measurable G)
    (hb : ∀ ω, |G ω| ≤ C) (ha : MeasurableSet A)
    (hs : ∀ ω, P.space.pos ω ∈ A ↔ ω ∈ A) (j : ℤ) :
    (∫ ω in A, G (P.follow.move j ω) ∂μ) =
      ∫ ω in A, upper P.space.pos G (P.time.move j ω) ∂μ := by
  have hall (k : ℤ) (ω : Ω) : P.space.move k ω ∈ A ↔ ω ∈ A :=
    Iff.of_eq (Axis.move_fixed (U := P.space) (fun x => x ∈ A) (fun x => propext (hs x)) k ω)
  let S := P.time.move (-j) ⁻¹' A
  have he : P.follow.move (-j) ⁻¹' A = S := Set.ext fun ω => hall _ _
  have hS := (h.time (-j)).measurable ha
  have hi : ∀ ω, P.space.pos ω ∈ S ↔ ω ∈ S := by
    intro ω
    simp only [S,Set.mem_preimage,Axis.pos]
    rw [P.comm (-j) 1, hall]
  have hf := (h.follow (-j)).restrict_preimage ha
  rw [he] at hf
  have ht := (h.time (-j)).restrict_preimage ha
  have h₁ := integral_pull hf (hm.comp (h.follow j).measurable)
  have h₂ := integral_pull ht ((measurable_upper (h.space 1).measurable hm).comp
    (h.time j).measurable)
  simp only [comp_apply,← P.follow.add,← P.time.add,add_neg_cancel,P.follow.zero,
    P.time.zero] at h₁ h₂
  exact h₁.symm.trans ((integral_upper_eq (restrict_invariant (h.space 1) hS hi) hm hb).symm.trans h₂)

theorem upper_on {T : Ω → Ω} (ht : MeasurePreserving T μ μ)
    (hm : Measurable G) (hb : ∀ ω, |G ω| ≤ C) (A : Set Ω) :
    Tendsto (fun n : ℕ => (n:ℝ)⁻¹ * ∑ j ∈ range n, ∫ ω in A, G (T^[j] ω) ∂μ)
      atTop (𝓝 (∫ ω in A, upper T G ω ∂μ)) := by
  have hi (j : ℕ) : Integrable (fun ω => G (T^[j] ω)) (μ.restrict A) :=
    integrable_of_bound (hm.comp (ht.iterate j).measurable) (fun _ => hb _)
  have ht' : Tendsto (fun n => ∫ ω in A, birkhoffAverage ℝ T G n ω ∂μ) atTop
      (𝓝 (∫ ω in A, upper T G ω ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => C) _ (integrable_const C) _
      (ae_restrict_of_ae (pointwise ht hm hb))
    · intro n
      change AEStronglyMeasurable (fun ω => birkhoffAverage ℝ T G n ω) (μ.restrict A)
      simp only [birkhoffAverage,birkhoffSum,smul_eq_mul]
      exact (integrable_finsetSum _ (fun i _ => hi i)).const_mul _ |>.aestronglyMeasurable
    intro n
    exact ae_of_all _ fun ω => (Real.norm_eq_abs _).le.trans (abs_average_le hb T ω n)
  apply ht'.congr'
  filter_upwards with n
  simp only [birkhoffAverage,birkhoffSum,smul_eq_mul,integral_const_mul]
  rw [integral_finsetSum _ (fun j _ => hi j)]

end Flow

end Directions.BandGap.Lift.Rank
