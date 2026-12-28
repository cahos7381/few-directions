module

public import Directions.Rigidity.BandGapAbsoluteCover

/-!
# Regular approximation transfers the compact estimate to each uniform stratum
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter Metric
open scoped Topology ENNReal

variable {μ : Measure ℂ} {γ β : Measure ℝ}
variable {A K : Set ℂ} {G : Set ℝ} {p q z : ℂ}
variable {g : ℂ → ℝ} {v w r s t u c d D ε a B M e x y : ℝ}

variable {S T : Set ℝ}


theorem compact_real_inside {u : ℝ} [IsFiniteMeasure β]
    (hs : MeasurableSet S) (hu : 0 ≤ u) (h : u < β.real S) :
    ∃ G ⊆ S, IsCompact G ∧ G.Nonempty ∧ u < β.real G := by
  have h₁ := (ENNReal.ofReal_lt_iff_lt_toReal hu (measure_ne_top β S)).mpr h
  obtain ⟨G,hg,hk,he⟩ := hs.exists_lt_isCompact h₁
  have hn : G.Nonempty := by
    by_contra hh
    rw [Set.not_nonempty_iff_eq_empty.mp hh,measure_empty] at he
    exact he.not_ge bot_le
  exact ⟨G,hg,hk,hn,(ENNReal.ofReal_lt_iff_lt_toReal hu (measure_ne_top β G)).mp he⟩

theorem uniform_mass_le [IsProbabilityMeasure μ] [IsFiniteMeasure γ] [NullSingletonClass γ]
    (hK : IsCompact K) (hB : ∀ p ∈ K, |p.re| ≤ B)
    (hv : ∀ p ∈ K, μ.map (slope p) ≤ γ)
    (ha : 0 < a) (hc : c ≤ 1) (hc₀ : 0 < c) (hc' : 2*B*c ≤ a)
    (hs : MeasurableSet S) (hz : volume S = 0) (he : 0 < ε) (q : PosRat) :
    (distantSlopes μ K a).real (uniformDirections μ γ K a ε S q) ≤
      ε * γ.real Set.univ / c := by
  have hm := hs.inter (small_gap_measurable μ γ hK a ε (ratVal q))
  have := distant_finite μ K a
  by_contra! hlt
  obtain ⟨G,hg,hk,hn,hx⟩ := compact_real_inside hm
    (div_nonneg (mul_nonneg he.le measureReal_nonneg) hc₀.le) hlt
  have h₁ := distant_null_bound hK hB hv ha hc hc₀ hc' hk hn
    (measure_mono_null (fun _ hh => (hg hh).1) hz) q.property he.le (fun _ hh => (hg hh).2)
  exact ((div_lt_iff₀ hc₀).mp hx).not_ge (by rw [mul_comm]; exact h₁)

end BandGap

end Directions
