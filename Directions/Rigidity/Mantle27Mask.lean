module

public import Directions.Rigidity.Mantle27Target

/-!
# A countable external family controlling all masked projection optimizers
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle

/-- A single countable family, fixed before choosing any projection measure.
The projected mask is `ν`, the remaining part of the retained denominator is
`ω`, and `r` is the desired constant fraction. A bound on the mass of arbitrary
Lebesgue null sets in the combined measure is the only smallness condition. -/
theorem mask_projection_family {R : ℝ} (hR : 0 < R) (M : ℝ) :
    ∃ S : Set (Polynomial ℝ), S.Countable ∧
      (∀ p ∈ S, DiskField R (polyField R p)) ∧
      ∀ (ω ν : Measure ℝ) [IsFiniteMeasure ω] [IsFiniteMeasure ν] (T L r ε : ℝ),
        T < R → (∀ᵐ x ∂(ω+ν), |x| ≤ T) → LogBound (ω+ν) L →
        r ∈ Icc (0:ℝ) 1 → ω.real univ + 2*(1-r)*ν.real univ = M →
        0 < ε → NullBound (ω+ν) ε →
          ∃ p ∈ S, ∀ f : ℝ → ℝ, Fraction ν f →
            (∫ x, f x ∂ν) = r * ν.real univ →
            Maximizes ν (externalField R p (background ω ν)) f →
            (∫ x, |f x - r| ∂ν) ≤ 5 * ε := by
  obtain ⟨S,hs,hP,h⟩ := countable_projection_family hR M
  refine ⟨S,hs,hP,?_⟩
  intro ω ν _ _ T L r ε ht hb hk hr hm hε hn
  have h₀ := hb.filter_mono (Measure.absolutelyContinuous_of_le (mask_sub ω ν)).ae_le
  have h₁ : ∀ᵐ x ∂target ω ν r, |x| ≤ R :=
    (hb.filter_mono (target_ac ω ν r).ae_le).mono fun _ hx => hx.trans ht.le
  have h₂ := projected_data h₁
  rw [target_size hr,hm] at h₂
  have h₃ : Fraction ν (fun _ => r) := ⟨measurable_const,ae_of_all _ fun _ => hr⟩
  obtain ⟨p,hp,hf⟩ := h ν (ν.singularPart volume)
    ((target ω ν r).singularPart (intervalCap R)) T L (realDensity ν volume)
    (fun _ => r) (background ω ν) _ _ ht h₀ hk.mask (realDensity_measurable _ _)
    (realDensity_nonneg _ _) (realDensity_split ν volume) h₃ h₂
    (target_fits R hr hk) ε hε
  refine ⟨p,hp,?_⟩
  intro f hv hf₀ hopt
  have he : (∫ x, f x ∂ν) = ∫ _x, r ∂ν := by
    rw [integral_const,smul_eq_mul,mul_comm,hf₀]
  refine (hf f hv he hopt).trans ?_
  linarith only [nullBound_singular hn.mask,nullBound_interval (hn.target hr) h₁]

end Directions.Mantle
