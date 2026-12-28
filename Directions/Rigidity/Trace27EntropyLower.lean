module

public import Directions.Rigidity.Trace27EntropyLimit
public import Directions.Rigidity.Mantle27BoxFlux

/-!
# Uniform entropy lower bound on a fixed square
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Wolff

open Filter Complex
open scoped Topology Classical

variable {u f g : ℂ → ℝ} {z v w : ℂ} {a b c d h r t R M C x y : ℝ}

open Real

variable {ε p q : ℝ}

def entropyCap (R M C : ℝ) := 8*R*fieldCap M + 8*R*M + π/2*(C*M) + 1

theorem lap_integral_bound (hu : ContDiff ℝ 2 u) (hR : 0 < R)
    (hx : ∀ z ∈ Q R, |dx u z| ≤ M) (hy : ∀ z ∈ Q R, |dy u z| ≤ M) :
    (∫ z in Q R, lap u z) ≤ 8*R*M := by
  have h1 := flux_dx hR (partial_c1 hu 1) hx
  have h2 := flux_dy hR (partial_c1 hu I) hy
  change |∫ z in Q R, dx (dx u) z| ≤ _ at h1
  change |∫ z in Q R, dy (dy u) z| ≤ _ at h2
  unfold lap
  rw [integral_add (entropy_integrable (f := dx (dx u)) (mixed_cont hu 1 1) R)
    (entropy_integrable (f := dy (dy u)) (mixed_cont hu I I) R)]
  linarith only [(abs_le.mp h1).2,(abs_le.mp h2).2]

theorem integral_div_field (hu : ContDiff ℝ 2 u) (hε : 0 < ε) (R : ℝ) :
    (∫ z in Q R, dx (fieldX ε u) z) + (∫ z in Q R,dy (fieldY ε u) z) =
      (∫ z in Q R,density ε u z) + (∫ z in Q R,lap u z) +
        (∫ z in Q R,mixedTerm ε u z) := by
  have ha := entropy_integrable (entropy_density_cont hu hε) R
  have hb := entropy_integrable (entropy_lap_cont hu) R
  have hc := entropy_integrable (mixed_term_cont hu hε) R
  rw [← integral_add (entropy_integrable (f := dx (fieldX ε u)) (partial_cont (fieldX_c1 hu hε) 1) R)
      (entropy_integrable (f := dy (fieldY ε u)) (partial_cont (fieldY_c1 hu hε) I) R),
    ← integral_add ha hb,← integral_add (f := fun z => density ε u z + lap u z) (ha.add hb) hc]
  exact integral_congr_ae (ae_of_all _ (div_field hu hε))

theorem GridBound.eventual_entropy (h : GridBound R M C u)
    (hu : ContDiff ℝ 2 u) (hR : 0 < R)
    (hx : ∀ z ∈ Q R, |dx u z| ≤ M) (hy : ∀ z ∈ Q R, |dy u z| ≤ M) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), -entropyCap R M C ≤ ∫ z in Q R, density ε u z := by
  filter_upwards [h.mixed hu,Ioc_mem_nhdsGT one_pos] with ε hm he
  have h1 := flux_dx hR (fieldX_c1 hu he.1) (field_bound_x he.1 he.2 hx hy)
  have h2 := flux_dy hR (fieldY_c1 hu he.1) (field_bound_y he.1 he.2 hx hy)
  unfold entropyCap
  linarith only [(abs_le.mp h1).1,(abs_le.mp h2).1,hm,integral_div_field hu he.1 R,
    lap_integral_bound hu hR hx hy]

theorem GridBound.entropy (h : GridBound R M C u)
    (hu : ContDiff ℝ 2 u) (hR : 0 < R)
    (hx : ∀ z ∈ Q R, |dx u z| ≤ M) (hy : ∀ z ∈ Q R, |dy u z| ≤ M)
    (hl : ∀ z ∈ Q R,0 ≤ lap u z) (hε : 0 < ε) :
    -entropyCap R M C ≤ ∫ z in Q R,density ε u z := by
  obtain ⟨t,ht,hp⟩ := ((h.eventual_entropy hu hR hx hy).and (Ioc_mem_nhdsGT hε)).exists
  refine ht.trans (setIntegral_mono_on (entropy_integrable (entropy_density_cont hu hp.1) R)
    (entropy_integrable (entropy_density_cont hu hε) R) (entropy_Q_compact R).measurableSet ?_)
  intro z hz
  unfold density logSize
  apply mul_le_mul_of_nonneg_right _ (hl z hz)
  have hs := hp.1
  exact div_le_div_of_nonneg_right (Real.log_le_log (by positivity)
    (add_le_add_right (pow_le_pow_left₀ hs.le hp.2 2) _)) (by norm_num)

end Wolff
end Directions
