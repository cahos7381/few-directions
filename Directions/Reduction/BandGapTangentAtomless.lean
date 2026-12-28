module

public import Directions.Reduction.BandGapTangentAtoms

/-!
# Recurrence rules out every measurable family of heavy conditional atoms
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

open TopologicalSpace

variable {κ : (ℂ × ℂ) → Measure ℂ} {ν : Measure (ℂ × ℂ)} {θ : ENNReal}

def observation (e : ℂ × ℂ) := (viewData e, e.2)

theorem observation_measurable : Measurable observation :=
  view_measurable.prodMk measurable_snd

theorem recurrent_not_atom (hfin : ∀ v, IsFiniteMeasure (κ v)) (ht : θ ≠ 0)
    (hsub : K ⊆ observation ⁻¹' heavyAtoms κ θ)
    (hr : Recurrent K e) : False := by
  let m := κ (viewData e)
  have hm : IsFiniteMeasure m := hfin _
  obtain ⟨U,hu,ho,_,he⟩ := (measurableSet_singleton e.2).exists_isOpen_sdiff_lt
    (measure_lt_top m _).ne ht
  obtain ⟨r,hpos,hs⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds (hu (Set.mem_singleton _)))
  obtain ⟨n,hn⟩ := (grain_limit.eventually_lt_const hpos).exists
  obtain ⟨f,hf,hv,hne,hclose⟩ := hr n
  have heq : viewData e = viewData f := Prod.ext hv.1 hv.2
  have hm' : θ ≤ m {f.2} := by
    unfold m
    rw [heq]
    exact hsub hf
  have hmem : f.2 ∈ U \ {e.2} :=
    ⟨hs (by rw [Metric.mem_ball, dist_eq_norm]; exact hclose.trans_lt hn), hne⟩
  exact he.not_ge (hm'.trans (measure_mono (Set.singleton_subset_iff.mpr hmem)))

theorem no_heavy_atoms [NullSingletonClass μ]
    (hn : NoReconstruction μ) (hκ : Measurable κ)
    (hfin : ∀ v, IsFiniteMeasure (κ v)) (ht : θ ≠ 0) :
    μ.prod μ (observation ⁻¹' heavyAtoms κ θ) = 0 := by
  by_contra h
  have hmeas := observation_measurable (atoms_measurable hκ hfin θ)
  obtain ⟨K,hsub,hk,hpos⟩ := hmeas.exists_lt_isCompact (pos_iff_ne_zero.mpr h)
  have hz : ∀ᵐ e ∂μ.prod μ, e ∉ K := by
    filter_upwards [recurrent_ae hn hk, ae_off_diagonal] with e he hne
    exact fun hm => recurrent_not_atom hfin ht hsub (he hm hne)
  rw [ae_iff] at hz
  exact hpos.ne' (by simpa using hz)

end BandGap

end Directions
