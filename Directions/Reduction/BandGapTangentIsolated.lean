module

public import Directions.Reduction.BandGapTangentMates

/-!
# Isolated targets in a compact observation fiber form a null set
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter
open scoped Topology

open Wiring Wiring.Sectors

variable {K : Set (ℂ × ℂ)} {e f : ℂ × ℂ} {r δ : ℝ}

variable {μ : Measure ℂ} [IsProbabilityMeasure μ]
variable {P : ℕ → Finset ℂ} {B : ℝ}

def isolated (K : Set (ℂ × ℂ)) (r : ℝ) :=
  (K ∩ {e | e.1 ≠ e.2}) \ ⋃ n, mates K r (grain n)

theorem isolated_measurable (hk : IsCompact K) (r : ℝ) :
    MeasurableSet (isolated K r) :=
  (hk.isClosed.measurableSet.inter (isOpen_ne_fun continuous_fst continuous_snd).measurableSet).diff
    (MeasurableSet.iUnion fun _ => (mates_compact hk r _).isClosed.measurableSet)

theorem observable_measurable (hn : NoReconstruction μ) (hk : MeasurableSet K)
    (ho : Observable K) : μ.prod μ K = 0 := by
  by_contra h
  obtain ⟨S,hs,hc,hpos⟩ := hk.exists_lt_isCompact (pos_iff_ne_zero.mpr h)
  exact hpos.ne' (hn S hc ⟨fun e he => ho.1 e (hs he),
    fun e he f hf => ho.2 e (hs he) f (hs hf)⟩)

theorem isolated_unique (he : e ∈ isolated K r) (hf : f ∈ isolated K r)
    (h₁ : e.1 = f.1) (h₂ : code (e.2-e.1) = code (f.2-f.1))
    (hd : ‖f.2-e.2‖ ≤ r) : e.2 = f.2 := by
  by_contra h
  have hpos := lt_min (norm_pos_iff.mpr (sub_ne_zero.mpr hf.1.2.symm))
    (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm h)))
  obtain ⟨n,hn⟩ := (grain_limit.eventually_lt_const hpos).exists
  apply he.2
  refine Set.mem_iUnion.mpr ⟨n,mem_mates.mpr ⟨he.1.1, f, hf.1.1,
    (commonLine_code he.1.2 hf.1.2).mpr ⟨h₁,h₂⟩, ?_, ?_, hd⟩⟩
  · exact hn.le.trans (min_le_left _ _)
  · exact hn.le.trans (min_le_right _ _)

theorem isolated_window (p : ℂ) :
    Observable (isolated K r ∩ Prod.snd ⁻¹' Metric.ball p (r/2)) := by
  refine ⟨fun _ he => he.1.1.2, fun e he f hf h₁ h₂ =>
    isolated_unique he.1 hf.1 h₁ h₂ ?_⟩
  have he' : dist e.2 p < r / 2 := he.2
  have hf' : dist f.2 p < r / 2 := hf.2
  rw [← dist_eq_norm]
  linarith [dist_triangle f.2 p e.2, dist_comm p e.2]

theorem isolated_null (hn : NoReconstruction μ) (hk : IsCompact K) (hr : 0 < r) :
    μ.prod μ (isolated K r) = 0 := by
  obtain ⟨T,_,ht,hcover⟩ := (hk.image continuous_snd).finite_cover_balls
    (show 0 < r/2 by positivity)
  let A (p : ℂ) := isolated K r ∩ Prod.snd ⁻¹' Metric.ball p (r/2)
  have hA (p) : μ.prod μ (A p) = 0 := observable_measurable hn
    ((isolated_measurable hk r).inter (measurable_snd (Metric.isOpen_ball.measurableSet)))
    (isolated_window p)
  have hsub : isolated K r ⊆ ⋃ p ∈ T, A p := by
    intro e he
    obtain ⟨p,hp,hx⟩ := Set.mem_iUnion₂.mp (hcover ⟨e,he.1.1,rfl⟩)
    exact Set.mem_iUnion₂.mpr ⟨p,hp,he,hx⟩
  exact measure_mono_null hsub ((measure_biUnion_null_iff ht.countable).mpr fun p _ => hA p)

end BandGap

end Directions
