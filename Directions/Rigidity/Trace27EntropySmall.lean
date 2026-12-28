module

public import Directions.Rigidity.Trace27EntropyLower

/-!
# Uniform Laplacian mass control on measurable sets of small gradient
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

variable {S : Set ℂ} {A δ : ℝ}

theorem size_small (hε : 0 < ε) (hx : |x| ≤ ε) (hy : |y| ≤ ε) :
    logSize ε x y ≤ 2 + Real.log ε := by
  have hs : x^2 + y^2 + ε^2 ≤ 3*ε^2 := by
    have hx' : x^2 ≤ ε^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hx 2
    have hy' : y^2 ≤ ε^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hy 2
    linarith
  have ht := Real.log_le_log (by positivity) hs
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow,Nat.cast_ofNat] at ht
  unfold logSize
  linarith only [ht,Real.log_le_self (show (0:ℝ) ≤ 3 by norm_num)]

theorem density_split (hε : 0 < ε) (he : ε ≤ 1)
    (hx : |dx u z| ≤ M) (hy : |dy u z| ≤ M) (hl : 0 ≤ lap u z)
    (ha : ∀ w ∈ S, |dx u w| ≤ ε) (hb : ∀ w ∈ S, |dy u w| ≤ ε) :
    density ε u z ≤ (sizeCap M + 2)*lap u z + Real.log ε * S.indicator (lap u) z := by
  unfold density
  by_cases hz : z ∈ S
  · rw [Set.indicator_of_mem hz,← add_mul]
    exact mul_le_mul_of_nonneg_right ((size_small hε (ha z hz) (hb z hz)).trans
      (by unfold sizeCap; linarith only [sq_nonneg M])) hl
  rw [Set.indicator_of_notMem hz,mul_zero,add_zero]
  exact mul_le_mul_of_nonneg_right ((logSize_bound hε he hx hy).trans
    (le_add_of_nonneg_right (by norm_num))) hl

theorem entropy_small (hu : ContDiff ℝ 2 u) (hR : 0 < R)
    (hx : ∀ z ∈ Q R, |dx u z| ≤ M) (hy : ∀ z ∈ Q R, |dy u z| ≤ M)
    (hl : ∀ z ∈ Q R,0 ≤ lap u z)
    (h : ∀ ε : ℝ,0 < ε → -A ≤ ∫ z in Q R,density ε u z)
    (hε : 0 < ε) (he : ε ≤ 1) (hs : MeasurableSet S) (ht : S ⊆ Q R)
    (ha : ∀ z ∈ S, |dx u z| ≤ ε) (hb : ∀ z ∈ S, |dy u z| ≤ ε) :
    -Real.log ε * (∫ z in S,lap u z) ≤ A + (sizeCap M + 2)*(8*R*M) := by
  have hi := entropy_integrable (entropy_lap_cont hu) R
  have hp : Integrable (fun z => (sizeCap M + 2)*lap u z) (volume.restrict (Q R)) :=
    hi.integrable.const_mul _
  have hq : Integrable (fun z => Real.log ε * S.indicator (lap u) z)
      (volume.restrict (Q R)) := (hi.indicator hs).integrable.const_mul _
  have hd := (h ε hε).trans (setIntegral_mono_on
    (entropy_integrable (entropy_density_cont hu hε) R)
    (hp.add hq) (entropy_Q_compact R).measurableSet
    (fun z hz => density_split hε he (hx z hz) (hy z hz) (hl z hz) ha hb))
  simp only [Pi.add_apply] at hd
  rw [integral_add hp hq,integral_const_mul,integral_const_mul,
    setIntegral_indicator hs,inter_eq_right.mpr ht] at hd
  have hc : 0 ≤ sizeCap M + 2 := by unfold sizeCap; positivity
  linarith only [hd,mul_le_mul_of_nonneg_left (lap_integral_bound hu hR hx hy) hc]

theorem entropy_vanish (R M A : ℝ) (hR : 0 < R) (hδ : 0 < δ) :
    ∃ ε : ℝ,0 < ε ∧ ∀ u : ℂ → ℝ, ContDiff ℝ 2 u →
      (∀ z ∈ Q R, |dx u z| ≤ M) → (∀ z ∈ Q R, |dy u z| ≤ M) →
      (∀ z ∈ Q R,0 ≤ lap u z) →
      (∀ r : ℝ,0 < r → -A ≤ ∫ z in Q R,density r u z) →
      ∀ S : Set ℂ,MeasurableSet S → S ⊆ Q R →
        (∀ z ∈ S, |dx u z| ≤ ε) → (∀ z ∈ S, |dy u z| ≤ ε) →
        (∫ z in S,lap u z) < δ := by
  let B := A + (sizeCap M + 2)*(8*R*M)
  have he := Real.tendsto_log_nhdsGT_zero.eventually (eventually_lt_atBot (-B/δ))
  obtain ⟨ε,ht,hh⟩ := (he.and (Ioo_mem_nhdsGT one_pos)).exists
  refine ⟨ε,hh.1,?_⟩
  intro u hu hx hy hl h S hs hS ha hb
  have hp := entropy_small hu hR hx hy hl h hh.1 hh.2.le hs hS ha hb
  have hc : 0 < -Real.log ε := neg_pos.mpr (Real.log_neg hh.1 hh.2)
  apply lt_of_mul_lt_mul_left _ hc.le
  exact hp.trans_lt (show B < -Real.log ε * δ by linarith only [(lt_div_iff₀ hδ).mp ht])

theorem grid_vanish (R M C : ℝ) (hR : 0 < R) (hδ : 0 < δ) :
    ∃ ε : ℝ,0 < ε ∧ ∀ u : ℂ → ℝ, ContDiff ℝ 2 u →
      (∀ z ∈ Q R, |dx u z| ≤ M) → (∀ z ∈ Q R, |dy u z| ≤ M) →
      (∀ z ∈ Q R,0 ≤ lap u z) → GridBound R M C u →
      ∀ S : Set ℂ,MeasurableSet S → S ⊆ Q R →
        (∀ z ∈ S, |dx u z| ≤ ε) → (∀ z ∈ S, |dy u z| ≤ ε) →
        (∫ z in S,lap u z) < δ := by
  obtain ⟨ε,he,h⟩ := entropy_vanish R M (entropyCap R M C) hR hδ
  exact ⟨ε,he,fun u hu hx hy hl hg => h u hu hx hy hl (fun _ => hg.entropy hu hR hx hy hl)⟩

end Wolff
end Directions
