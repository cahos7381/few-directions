module

public import Directions.Reduction.SlabDiameter

/-!
# Selection from the two outer parts of a centered slice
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

/-- Split the two tails of mass m/2 each. The selected pieces are μ and ν.
The residual pieces are α and β. The sum includes both orders of a pair. -/
def Selection (γ : Measure ℝ) (a b m t : ℝ) : Prop :=
  ∃ μ ν α β : Measure ℝ, IsFiniteMeasure μ ∧ IsFiniteMeasure ν ∧
    IsFiniteMeasure α ∧ IsFiniteMeasure β ∧
    Within (μ + α) a (3 / 2) ∧ Within (ν + β) (-3 / 2) (-b) ∧
    mass (μ + α) = m / 2 ∧ mass (ν + β) = m / 2 ∧ mass (μ + ν) = t ∧
    energy (μ + ν) γ + energy (μ + ν) (α + β) ≤ 3 / 2 * t +
      (energy (μ + α) (μ + α) + energy (ν + β) (ν + β)) / 2

/-- A whole family of shrinking tail tests. -/
def Tests (γ : Measure ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ m : ℝ, 0 < m → m ≤ 1 / 2 → ∃ a b : ℝ,
    a ∈ Set.Icc (-3 / 2 : ℝ) (3 / 2) ∧ b ∈ Set.Icc (-3 / 2 : ℝ) (3 / 2) ∧
    f (1 - m) = (a + b) / 2 ∧ ∀ t : ℝ, 0 < t → t < m → Selection γ a b m t

theorem two_lower [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure γ]
    (hγ : Bounded γ) (hm : mass γ = 1) (hc : first γ = 0)
    (ha : -3 / 2 ≤ a) (hb : -3 / 2 ≤ b)
    (hp : Within μ a (3 / 2)) (hn : Within ν (-3 / 2) (-b)) :
    a * mass μ + b * mass ν ≤ energy (μ + ν) γ := by
  have hμ : Bounded μ := within_mono hp ha le_rfl
  have hν : Bounded ν := within_mono hn le_rfl (by linarith)
  rw [energy_add_first hμ hν hγ]
  refine add_le_add (energy_floor hμ hγ ?_) (energy_floor hν hγ ?_)
  · exact hp.mono fun x hx => hx.1.trans ((le_abs_self x).trans (centered_lower hγ hm hc x))
  · exact hn.mono fun x hx =>
      (show b ≤ -x by linarith [hx.2]).trans ((neg_le_abs x).trans (centered_lower hγ hm hc x))

theorem across_lower [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [IsFiniteMeasure α] [IsFiniteMeasure β] (ha : -3 / 2 ≤ a) (hb : -3 / 2 ≤ b)
    (hp : Within (μ + α) a (3 / 2)) (hn : Within (ν + β) (-3 / 2) (-b)) :
    (a + b) * (mass μ * mass β + mass ν * mass α) ≤ energy (μ + ν) (α + β) := by
  obtain ⟨p, u⟩ := within_sum.mp hp
  obtain ⟨n, v⟩ := within_sum.mp hn
  have hμ : Bounded μ := within_mono p ha le_rfl
  have hν : Bounded ν := within_mono n le_rfl (by linarith)
  have hα : Bounded α := within_mono u ha le_rfl
  have hβ : Bounded β := within_mono v le_rfl (by linarith)
  rw [energy_add_first hμ hν (bounded_sum hα hβ), energy_add_second hμ hα hβ,
    energy_add_second hν hα hβ, mul_add]
  refine add_le_add (le_add_of_nonneg_of_le (energy_nonneg _ _) (energy_lower hμ hβ ?_))
    (le_add_of_le_of_nonneg (energy_lower hν hα ?_) (energy_nonneg _ _))
  · exact p.mono fun x hx => v.mono fun y hy =>
      (show a + b ≤ x - y by linarith [hx.1, hy.2]).trans (le_abs_self _)
  · exact n.mono fun x hx => u.mono fun y hy =>
      (show a + b ≤ -(x - y) by linarith [hx.2, hy.1]).trans (neg_le_abs _)

theorem tails_of_selections [IsFiniteMeasure γ] (hγ : Bounded γ) (hm : mass γ = 1)
    (hc : first γ = 0) (ha : a ∈ Set.Icc (-3 / 2 : ℝ) (3 / 2))
    (hb : b ∈ Set.Icc (-3 / 2 : ℝ) (3 / 2))
    (hs : ∀ t : ℝ, 0 < t → t < m → Selection γ a b m t) :
    TwoTails a b m := by
  intro t ht hu
  obtain ⟨μ, ν, α, β, hμ, hν, hα, hβ, hp, hn, hp', hn', hv, hsel⟩ := hs t ht hu
  have bp : Bounded (μ + α) := within_mono hp ha.1 le_rfl
  have bn : Bounded (ν + β) := within_mono hn le_rfl (by linarith [hb.1])
  have se := same_side bp hp ha.2
  have sn := same_side bn hn (by linarith [hb.2])
  rw [hp'] at se
  rw [hn'] at sn
  have h1 := two_lower hγ hm hc ha.1 hb.1 (within_sum.mp hp).1 (within_sum.mp hn).1
  have h2 := across_lower ha.1 hb.1 hp hn
  rw [mass_add] at hp' hn' hv
  have hv' : mass ν = t - mass μ := by linarith
  have hx : mass β = m / 2 - t + mass μ := by linarith
  have hy : mass α = m / 2 - mass μ := by linarith
  rw [hv'] at h1
  rw [hv', hx, hy] at h2
  refine ⟨mass μ, ?_⟩
  linarith only [h1, h2, hsel, se, sn]

theorem tests_cap [IsFiniteMeasure γ] {f : ℝ → ℝ}
    (hγ : Bounded γ) (hm : mass γ = 1) (hc : first γ = 0)
    (he : f 1 ≤ 3 / 2) (hs : Tests γ f) :
    ∀ u ∈ Set.Icc (1 / 2 : ℝ) 1, f u ≤ cap u := by
  intro u hu
  rcases hu.2.eq_or_lt with rfl | ult
  · simpa [cap] using he
  have pos := sub_pos.mpr ult
  obtain ⟨a, b, ha, hb, hu', hh⟩ := hs (1 - u) pos (by linarith [hu.1])
  have h := cap_bound ha.2 hb.2 pos (tails_of_selections hγ hm hc ha hb hh)
  rw [← hu', sub_sub_cancel] at h
  exact h

end Slab

end Directions
