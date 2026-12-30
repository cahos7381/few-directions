module

public import Addenda.Limits.BandGapMinimaMeasurable

/-!
# Egorov reduction on the set of minima without assuming full measure there
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter Metric
open scoped Topology ENNReal

variable {μ ν : Measure ℂ} {p z w : ℂ} {r R A c e : ℝ} {K E S : Set ℂ}


open Wolff

theorem uniform_piece [IsFiniteMeasure μ] (hs : MeasurableSet S)
    (hp : 0 < μ S) (ht : S ⊆ thin μ) :
    ∃ E ⊆ S, IsCompact E ∧ 0 < μ E ∧ uniformLight μ E := by
  have hn := measure_ne_top μ S
  obtain ⟨T,hT,hm,hb,hu⟩ := tendstoUniformlyOn_of_ae_tendsto
    (fun k => (ratio_measurable μ k).stronglyMeasurable)
    (stronglyMeasurable_const (b := (0:ℝ))) hs hn
    (ae_of_all μ fun _ hx => ht hx) (ENNReal.half_pos hp.ne')
  have hd : 0 < μ (S \ T) := by
    rw [measure_sdiff hT hm.nullMeasurableSet (measure_ne_top μ T)]
    exact tsub_pos_of_lt (hb.trans_lt (ENNReal.half_lt_self hp.ne' hn))
  obtain ⟨E,he,hc,hp',_⟩ := trimmed (hs.diff hm) hd (ae_of_all μ fun _ => True.intro)
  refine ⟨E,he.trans Set.sdiff_subset,hc,hp',?_⟩
  intro A hA
  obtain ⟨R,hR,hq⟩ := uniform_of_ticks hu A hA
  exact ⟨R,hR,fun p hh => hq p (he hh)⟩

theorem global_uniform_null [IsFiniteMeasure μ] (hk : IsCompact K)
    (hμ : ∀ᵐ y ∂μ, y ∈ K) (hc : IsCompact E) (hl : uniformLight μ E)
    (hm : ∀ p ∈ E, globalMinimum μ p) : μ E = 0 := by
  by_contra h
  obtain ⟨p,hp⟩ := nonempty_of_measure_ne_zero h
  obtain ⟨r,hr,hq⟩ := hl 1 one_pos
  have hz := all_regular_of_minimum (hm p hp)
    (regular_of_light hk hμ (hq p hp) zero_le_one hr)
  exact h (compact_minima hk hμ hc hl hz
    (fun z h => (minimum_iff_plane hz).mp (hm z h)))

theorem global_minima_thin_null [IsFiniteMeasure μ] (hk : IsCompact K)
    (hμ : ∀ᵐ y ∂μ, y ∈ K) :
    μ (thin μ ∩ {p : ℂ | globalMinimum μ p}) = 0 := by
  by_contra h
  obtain ⟨E,he,hc,hn,hl⟩ := uniform_piece
    ((thin_measurable μ).inter (global_minima_measurable μ)) (pos_iff_ne_zero.mpr h)
    Set.inter_subset_left
  exact hn.ne' (global_uniform_null hk hμ hc hl fun _ hp => (he hp).2)

end BandGap

end Directions
