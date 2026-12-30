module

public import Addenda.Limits.BandGapTraceLogCanonical

/-!
# Continuity on uniform pieces and nonpolar compact subsets of every positive trace image
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter Metric Wolff
open scoped Topology ENNReal

variable {μ : Measure ℂ} {p z w x y c : ℂ} {r t d R M A δ ε : ℝ}
    {K E S T : Set ℂ} {f : ℂ → ℂ}

variable {b g : ℂ → ℝ} {B : ℝ}

variable {C H : ℝ}


theorem soft_gradient_continuous [IsFiniteMeasure μ] (hk : IsCompact K)
    (hμ : ∀ᵐ y ∂μ, y ∈ K) (he : 0 < ε) (E : Set ℂ) :
    Continuous (softGradient μ ε E) := by
  let u := softPotential μ (s ε E)
  have hs := variable_continuous ε E
  have hp := soft_radius_pos he E
  have hu : ContDiff ℝ 2 u := softPotential_contDiff hk hμ hs hp
  have hx : Continuous (dx u) := (partial_c1 hu 1).continuous
  have hy : Continuous (dy u) := (partial_c1 hu I).continuous
  have heq : softGradient μ ε E = fun z => (dx u z : ℂ) - I * (dy u z : ℂ) :=
    funext fun z => (softPotential_grad hk hμ hs hp z).symm
  rw [heq]
  exact hx.ofReal.sub (continuous_const.mul hy.ofReal)

theorem trace_continuous_on [IsFiniteMeasure μ] (hk : IsCompact K)
    (hμ : ∀ᵐ y ∂μ, y ∈ K) (hl : uniformLight μ E) (ht : uniformTrace μ E f) :
    ContinuousOn f E := by
  have he : TendstoUniformlyOn (fun ε => softGradient μ ε E) f (𝓝[>] 0) E := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro δ hδ
    filter_upwards [trace_gradient_ball hl ht hδ,self_mem_nhdsWithin] with ε he hp p hm
    rw [dist_comm,dist_eq_norm]
    exact he p hm p (mem_closedBall_self (show 0 < ε from hp).le)
  apply he.continuousOn
  exact (eventually_mem_nhdsWithin.mono fun ε he =>
    (soft_gradient_continuous hk hμ (show 0 < ε from he) E).continuousOn).frequently

theorem trace_image_nonpolar [IsFiniteMeasure μ] (hk : IsCompact K)
    (hμ : ∀ᵐ y ∂μ, y ∈ K) (hc : IsCompact E) (hp : 0 < μ E)
    (hf : Measurable f) (hl : uniformLight μ E) (ht : uniformTrace μ E f) :
    IsCompact (f '' E) ∧ ¬ logPolar (f '' E) := by
  have hi := hc.image_of_continuousOn (trace_continuous_on hk hμ hl ht)
  have hv : ∀ᵐ w ∂(μ.restrict E).map f, w ∈ f '' E := by
    rw [ae_map_iff (p := fun w => w ∈ f '' E) hf.aemeasurable hi.measurableSet]
    exact (ae_restrict_mem hc.measurableSet).mono fun _ h => Set.mem_image_of_mem f h
  have hw : 0 < (μ.restrict E).map f Set.univ := by
    rw [Measure.map_apply hf MeasurableSet.univ,Set.preimage_univ,Measure.restrict_apply_univ]
    exact hp
  obtain ⟨ν,hν,ha,H,hH,hh⟩ := trace_normalize hw hv (trace_log_global hk hμ hc hf hl ht)
  refine ⟨hi,fun h => ?_⟩
  have he := h _ (Set.Subset.refl _) hi ν hν ha
  have hb := lintegral_mono (μ := ν) (g := fun _ => H) hh
  rw [he,lintegral_const,measure_univ,mul_one] at hb
  exact hH (top_le_iff.mp hb)

end BandGap

end Directions
