module

public import Directions.Rigidity.SailDistort

/-!
# Control of each signed Hankel weight up to the boundary
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Sail

open Filter MeasureTheory Set Mantle Plex Frost BandGap Orchard
open scoped Classical Topology
variable {μ ν ρ Λ : Measure ℂ} {σ : Measure ℝ} {S T U : Set ℂ}
  {Q H R L J : ℕ → Finset ℂ} {C α B b E M K W : ℝ} {v z x y : ℂ}
  {P D A : Finset ℂ} {a f g : ℂ → ℝ} {F : ℂ → ℂ} {l r φ : ℕ → ℕ}
  {ω : ℕ → ℂ → ℂ}

open Fekete Bearing Canopy Wiring
variable {n m k : ℕ} {u : ℂ → ℂ}

variable [IsFiniteMeasure μ]

theorem signed_upper (h : Patch Q H R μ Λ a g ω C α B) (hk : 0≤K) (hf : Continuous F) :
    ∃ D : ℝ, 0≤D ∧ ∀ᶠ i in atTop, ∀ x ∈ R i, ∀ v : ℂ, v.im≠0 → ‖v‖≤K →
      ‖signed (Q i) (H i) (R i) (ω i) F v x‖ ≤ Real.exp ((Q i).card*(D*light v)) := by
  have := isFiniteMeasure_of_le _ h.active.part_le
  have := isFiniteMeasure_of_le _ h.retained.part_le
  obtain ⟨d,hd,hD⟩ := jac_lower h.cover hk
  obtain ⟨e,he,hA⟩ := jac_lower h.domain hk
  obtain ⟨c,hc⟩ := (isCompact_closedBall (0:ℂ) (B*K+B)).exists_bound_of_continuousOn
    hf.continuousOn
  have hm : ∀ᶠ i in atTop, directionRatio (Q i) ≤ 2 :=
    h.law.eventual
  refine ⟨d+e+(2*K+|c|),by positivity,?_⟩
  filter_upwards [hD,hA,h.points.bound,h.domain.sub,h.phase,h.points.card_pos,hm]
    with i hi hj hb hs hu hn hq x hx v hv hw
  have hx' := hs hx
  have ht : (F (project v x)).re ≤ |c| :=
    ((Complex.re_le_norm _).trans (hc _ (by simpa using projected_norm (hb x hx') hw))).trans
      (le_abs_self c)
  have hh : logWeight (Q i) (signed (Q i) (H i) (R i) (ω i) F v) x ≤
      (d+e+(2*K+|c|))*light v := by
    rw [log_signed hv (hu x hx) hn]
    linarith only [hi x hx' v hv hw,hj x hx' v hv hw,ht,factor_bound hq hn hv hw,
      mul_le_mul_of_nonneg_left (light_one v) (show 0≤2*K+|c| by positivity)]
  rw [logWeight,div_le_iff₀' hn] at hh
  exact (Real.log_le_iff_le_exp (norm_pos_iff.mpr (signed_ne hv (hu x hx)))).mp hh

end Sail

end Directions
