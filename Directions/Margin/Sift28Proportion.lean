module

public import Directions.Margin.Sift28Third

/-!
# Density of marks controlled solely by the surplus over three halves
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace BandGap.Sift

open MeasureTheory Filter Wiring Wiring.Sectors
open scoped Classical Topology ENNReal
variable {P A Q : ℕ → Finset ℂ} {μ ν Λ : Measure ℂ} {δ : ℕ → ℝ}
variable {B c D C α : ℝ}

theorem grows {a : ℝ} (ha : 0 < a) (hs : Tendsto (fun i => (P i).card) atTop atTop)
    (hm : ∀ i, a*(P i).card ≤ ((A i).card:ℝ)) :
    Tendsto (fun i => (A i).card) atTop atTop := by
  apply tendsto_atTop.2
  intro n
  have ht : Tendsto (fun i => a*((P i).card:ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp hs).const_mul_atTop ha
  filter_upwards [ht.eventually (eventually_ge_atTop (n:ℝ))] with i hi
  exact_mod_cast hi.trans (hm i)

theorem marked_proportion [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {a : ℝ} (ha : 0 < a) (hc : 3/2 ≤ c) (hs : Tendsto (fun i => (P i).card) atTop atTop)
    (hg : ∀ i, General (P i)) (hb : ∀ i, ∀ x ∈ P i, ‖x‖ ≤ B)
    (hm : ∀ i, ((lines (P i)).card:ℝ) ≤ c * (P i).card)
    (he : EmpiricalLimit P μ) (hl : ∀ p d, μ (rayLine p d) = 0)
    (hn : NoReconstruction μ)
    (hsub : ∀ i, A i ⊆ P i) (hp : ∀ i, 0 < (A i).card)
    (hmany : ∀ i, a*(P i).card ≤ ((A i).card:ℝ))
    (hd : ∀ i, 0 ≤ δ i) (ht : Tendsto δ atTop (𝓝 0))
    (hw : ∀ i, Grouped (P i) (A i) (δ i)) : a ≤ 3*(2*c-3) := by
  have hne := fun i => card_pos.mp (hp i)
  have hD (i) : ((P i).card:ℝ) ≤ a⁻¹ * (A i).card :=
    (le_inv_mul_iff₀ ha).mpr (hmany i)
  have hK : ∀ i, (↑(A i) : Set ℂ) ⊆ Metric.closedBall 0 B := by
    intro i x hx
    simpa using hb i x (hsub i hx)
  obtain ⟨φ,ν,hφ,hν,hv⟩ := empirical_subsequence hne (isCompact_closedBall _ _) hK
  have hμ : EmpiricalLimit (P ∘ φ) μ := fun f hf => (he f hf).comp hφ.tendsto_atTop
  have hh := sub_empirical_le hμ hv (fun i => hsub (φ i)) (inv_pos.mpr ha) (fun i => hD (φ i))
  have := sub_diffuse hh
  have hi : Tint.Admission (P ∘ φ) (A ∘ φ) ν (δ ∘ φ) B c a⁻¹ :=
    ⟨fun i => hw (φ i),fun i => hsub (φ i),fun i => hne (φ i),fun i => hD (φ i),
      fun i => hd (φ i),ht.comp hφ.tendsto_atTop,hc,fun i => hb (φ i),fun i => hm (φ i),hv⟩
  have hj := third hi (fun i => (hg (φ i)).mono (hsub (φ i)))
    ((grows ha hs hmany).comp hφ.tendsto_atTop) (sub_line hh hl) (sub_no_reconstruction hh hn)
  rw [←div_eq_mul_inv,le_div_iff₀ ha] at hj
  linarith

theorem no_marked (h : Marked P A μ δ) : False := by
  have := h.probability
  have := h.diffuse
  have hs := marked_proportion (by norm_num : (0:ℝ) < 0.01205)
    (by norm_num : (3:ℝ)/2 ≤ 1.502) h.size (fun i => (h.regular i).gen)
    h.bounded h.ratio h.limit h.line h.graph h.sub h.positive h.many
    (fun i => (h.slack i).le) h.vanish h.grouped
  norm_num at hs

theorem residual_reduction
    (h : ∀ N : ℕ, ∃ S : Finset ℂ, N ≤ S.card ∧ General S ∧
      ((lines S).card : ℝ) ≤ 1.502 * S.card ∧ ¬ Chief S 2) :
    ∃ (Q : ℕ → Finset ℂ) (ν : Measure ℂ) (C α : ℝ), Retained Q ν C α := by
  rcases dichotomy h with ⟨_,_,_,_,hw⟩|he
  · exact (no_marked hw).elim
  exact he

end BandGap.Sift

end Directions
