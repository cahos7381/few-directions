module

public import Directions.Reduction.Trace27MassCap

/-!
# Uniform diffuseness for pairs of positive separated half-lines
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

variable {S : Set (Measure ℝ)} {μ : Measure ℝ} {p : CutPair} {R C c : ℝ}

/-- One fixed separated half-line of mass at least m can be used as the
second group in the ordinary-slice rectangle inequality. -/
def AwayMass (μ : Measure ℝ) (δ m a b : ℝ) : Prop :=
  (∃ u : ℝ, b + δ ≤ u ∧ m ≤ μ.real (Ioi u)) ∨
  (∃ u : ℝ, u + δ ≤ a ∧ m ≤ μ.real (Iic u))

/-- The uniform local screen after passing to a transverse product law.
Only a qualitative dependence of D on δ, m, and q is used. -/
def WindowScreen (S : Set (Measure ℝ)) : Prop :=
  ∀ δ m : ℝ, 0 < δ → 0 < m →
    ∀ q : ℕ, 0 < q → ∃ D : ℝ, 0 ≤ D ∧
      ∀ μ ∈ S, ∀ a b : ℝ, a ≤ b → AwayMass μ δ m a b →
        μ.real (Ioc a b) * m ≤ mass μ ^ 2 / q + D * (b - a) * mass μ ^ 2

def marked (S : Set (Measure ℝ)) (p : CutPair) (c : ℝ) :=
  {μ ∈ S | c ≤ pairMass p μ}

theorem marked_sides (hs : TestedBox S R C) (hc : 0 < c) (h : μ ∈ marked S p c) :
    c / pairBound C p ≤ leftMass p μ ∧ c / pairBound C p ≤ rightMass p μ := by
  have := (hs μ h.1).1
  have hm := hs.mass_le h.1 (hc.trans_le h.2)
  rw [div_le_iff₀ (pairBound_pos _ _), div_le_iff₀ (pairBound_pos _ _)]
  constructor
  · exact h.2.trans (mul_le_mul_of_nonneg_left ((rightMass_le p μ).trans hm) (leftMass_nn _ _))
  · rw [mul_comm]
    exact h.2.trans (mul_le_mul_of_nonneg_right ((leftMass_le p μ).trans hm) (rightMass_nn _ _))

theorem marked_away (hs : TestedBox S R C) (hc : 0 < c) (h : μ ∈ marked S p c)
    {a b : ℝ} (hh : b - a < (hi p - lo p) / 3) :
    AwayMass μ ((hi p - lo p) / 3) (c / pairBound C p) a b := by
  obtain ⟨hl, hr⟩ := marked_sides hs hc h
  by_cases hx : b + (hi p - lo p) / 3 ≤ hi p
  · exact Or.inl ⟨hi p, hx, hr⟩
  · exact Or.inr ⟨lo p, by linarith, hl⟩

theorem marked_diffuse (hs : TestedBox S R C) (hw : WindowScreen S)
    (p : CutPair) (hc : 0 < c) : Diffuse (marked S p c) := by
  intro ε he
  let δ := (hi p - lo p) / 3
  let M := pairBound C p
  let m := c / M
  have hd : 0 < δ := div_pos (sub_pos.mpr (cut_gap _)) (by norm_num)
  have hM : 0 < M := pairBound_pos _ _
  have hm : 0 < m := div_pos hc hM
  have hp : 0 < ε * m / 2 := by positivity
  obtain ⟨q, hq⟩ := exists_nat_gt (M^2 / (ε * m / 2))
  have hn : 0 < (q : ℝ) := (show 0 < M^2 / (ε * m / 2) by positivity).trans hq
  have hq' : M^2 / (q : ℝ) < ε * m / 2 := by
    rw [div_lt_iff₀ hn, mul_comm]
    exact (div_lt_iff₀ hp).mp hq
  obtain ⟨D, hD, H⟩ := hw δ m hd hm q (by exact_mod_cast hn)
  let K := 1 + D*M^2
  have hk : 0 < K := by unfold K; positivity
  refine ⟨min δ (ε * m / 2 / K), lt_min hd (div_pos hp hk), ?_⟩
  intro ν hv a b hab
  by_cases h : a ≤ b
  case neg => rw [Ioc_eq_empty_of_le (not_le.mp h).le, measureReal_empty]; exact he.le
  obtain ⟨hgap, hwidth⟩ := lt_min_iff.mp hab
  have hside := marked_away hs hc hv hgap
  have hbound : mass ν ≤ M := hs.mass_le hv.1 (hc.trans_le hv.2)
  have hsq : mass ν ^ 2 ≤ M^2 := sq_le_sq₀ (mass_pos _) hM.le |>.mpr hbound
  have h₁ := (div_le_div_of_nonneg_right hsq hn.le).trans hq'.le
  have h₂ : D * (b-a) * mass ν ^ 2 ≤ ε * m / 2 := by
    apply le_trans (mul_le_mul_of_nonneg_left hsq (mul_nonneg hD (sub_nonneg.mpr h)))
    have ht := (lt_div_iff₀ hk).mp hwidth
    unfold K at ht
    linarith only [ht, h]
  apply le_of_mul_le_mul_right _ hm
  linarith only [H ν hv.1 a b h hside, h₁, h₂]

end Trace
end Directions
