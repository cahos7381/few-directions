module

public import Addenda.Limits.BandGapTracePolarLight

/-!
# Horizontal local biholomorphisms cannot concentrate principal sites on polar targets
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

variable {u v : ℂ → ℝ} {D L : ℝ} {h : ℂ → ℂ}

variable {a : ℂ} {ρ : ℝ}

variable {F : ℂ × ℂ → ℂ} {q : ℂ × ℂ} {n : ℕ}
open scoped ContDiff

variable {φ : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)}


theorem horizontal_regular_null (μ : Measure ℂ) [IsFiniteMeasure μ]
    (ho : IsOpen S) (hf : ContinuousOn h S) (hL : 0 < L)
    (ha : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ L * dist (h x) (h y))
    (hs : MeasurableSet T) (hp : logPolar T) :
    μ {p ∈ S | p ∈ traceSites μ (traceValue μ) ∧ h p ∈ T} = 0 := by
  let g := S.piecewise h (fun _ => 0)
  have hg : Measurable g := hf.measurable_piecewise continuousOn_const ho.measurableSet
  have hu (p : ℂ) (hp : p ∈ S) : g p = h p := Set.piecewise_eq_of_mem _ _ _ hp
  let W := S ∩ (traceSites μ (traceValue μ) ∩ g ⁻¹' T)
  have hw : {p ∈ S | p ∈ traceSites μ (traceValue μ) ∧ h p ∈ T} ⊆ W := by
    rintro p ⟨hp,hd,ht⟩
    exact ⟨hp,hd,show g p ∈ T by rwa [hu p hp]⟩
  refine measure_mono_null hw ?_
  by_contra hn
  have ham : MeasurableSet W := ho.measurableSet.inter
    ((trace_measurable μ (trace_value_measurable μ)).inter (hg hs))
  obtain ⟨E,he,hc,hm,hl,_⟩ := trace_piece (trace_value_measurable μ) ham
    (fun _ h => h.2.1) (pos_iff_ne_zero.mpr hn)
  have hv : ContinuousOn g E := (hf.congr hu).mono (fun _ h => (he h).1)
  have hi : g '' E ⊆ T := Set.image_subset_iff.mpr fun _ h => (he h).2.2
  refine light_image_nonpolar hc hm hl hg hv hL ?_ (fun K hk => hp K (hk.trans hi))
  intro x hx y hy
  rw [hu x (he hx).1,hu y (he hy).1]
  exact ha x (he hx).1 y (he hy).1

theorem horizontal_polar_patch (μ : Measure ℂ) [IsFiniteMeasure μ]
    (hh : AnalyticAt ℂ h p) (hd : deriv h p ≠ 0)
    (hs : MeasurableSet T) (hp : logPolar T) :
    ∃ S ∈ 𝓝 p, μ {z ∈ S | z ∈ traceSites μ (traceValue μ) ∧ h z ∈ T} = 0 := by
  have hu := hh.hasStrictDerivAt
  obtain ⟨L,W,hW,hl⟩ := (hu.to_localInverse hd).hasStrictFDerivAt.exists_lipschitzOnWith
  have hn : ∀ᶠ x in 𝓝 p, h x ∈ W := hh.continuousAt.eventually hW
  obtain ⟨S,ha,ho,hq⟩ := _root_.mem_nhds_iff.mp
    ((hn.and (hu.eventually_left_inverse hd)).and hh.eventually_analyticAt)
  refine ⟨S,ho.mem_nhds hq,horizontal_regular_null μ ho
    (fun _ h => (ha h).2.continuousAt.continuousWithinAt)
    (by positivity : 0 < (L:ℝ)+1) ?_ hs hp⟩
  intro x hx y hy
  have he := hl.dist_le_mul _ (ha hx).1.1 _ (ha hy).1.1
  rw [(ha hx).1.2,(ha hy).1.2] at he
  exact he.trans (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg)

end BandGap

end Directions
