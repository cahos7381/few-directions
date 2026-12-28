module

public import Directions.Rigidity.BandGapLengthProject

/-!
# Length-diffuse measures are singular to every measure carried by sigma-finite length
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter Metric
open scoped Topology ENNReal

variable {μ ξ Λ ν ω η : Measure ℂ} {S T : Set ℂ} {p : ℂ} {C u r : ℝ}


open scoped NNReal
variable {v : ℂ} {K : ℝ≥0} {f : ℂ → ℂ} {t : ℝ≥0∞}


/-- Carried by a countable union of sets of finite one-dimensional Hausdorff measure. -/
def LengthCarried (ν : Measure ℂ) : Prop :=
  ∃ T : ℕ → Set ℂ, (∀ n, μH[1] (T n) ≠ ⊤) ∧ ν (⋃ n, T n)ᶜ = 0

theorem length_carried_of_sigma [SigmaFinite ((μH[1] : Measure ℂ).restrict S)]
    (h : ν Sᶜ = 0) : LengthCarried ν := by
  let ξ := (μH[1] : Measure ℂ).restrict S
  refine ⟨fun n => spanningSets ξ n ∩ S,fun n => ?_,?_⟩
  · rw [← Measure.restrict_apply (measurableSet_spanningSets _ n)]
    exact (measure_spanningSets_lt_top _ n).ne
  · rw [← Set.iUnion_inter,iUnion_spanningSets,Set.univ_inter]
    exact h

theorem length_diffuse_sigma (h : LengthDiffuse μ)
    [SigmaFinite ((μH[1] : Measure ℂ).restrict S)] : μ S = 0 := by
  let ξ := (μH[1] : Measure ℂ).restrict S
  have he : (⋃ n, spanningSets ξ n ∩ S) = S := by
    rw [← Set.iUnion_inter,iUnion_spanningSets,Set.univ_inter]
  rw [← he]
  apply measure_iUnion_null
  intro n
  apply h
  rw [← Measure.restrict_apply (measurableSet_spanningSets _ n)]
  exact (measure_spanningSets_lt_top _ n).ne

theorem diffuse_singular_carried (h : LengthDiffuse ω) (hc : LengthCarried ν) :
    ω ⟂ₘ ν := by
  obtain ⟨T,ht,hc⟩ := hc
  have h₀ := measure_iUnion_null (μ := ω) (fun n => h (T n) (ht n))
  refine ⟨toMeasurable ω (⋃ n,T n),measurableSet_toMeasurable _ _,?_,?_⟩
  · rw [measure_toMeasurable,h₀]
  · exact measure_mono_null (Set.compl_subset_compl.mpr (subset_toMeasurable _ _)) hc

theorem diffuse_ac_carried_zero (h : LengthDiffuse ω) (hc : LengthCarried ν)
    (ha : ω ≪ ν) : ω = 0 := by
  obtain ⟨S,_,hs,hsc⟩ := diffuse_singular_carried h hc
  rw [← Measure.measure_univ_eq_zero,← Set.union_compl_self S]
  exact measure_union_null hs (ha hsc)

end BandGap

end Directions
