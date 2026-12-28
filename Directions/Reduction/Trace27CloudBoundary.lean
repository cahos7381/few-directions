module

public import Directions.Reduction.Trace27CloudAxes

/-!
# Negligible boundaries for masks, bands and closed internal-pair tests
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

namespace SampleScreen

open Filter BandGap
open scoped Topology Classical

variable {ρ : Measure (ℝ × ℝ)} {X Y : Set ℝ} {U : Set (ℝ × ℝ)}

theorem null_frontier_mask {f : ℝ × ℝ → ℝ} (hf : Continuous f)
    (hz : ∀ a : ℝ, ρ (f ⁻¹' {a}) = 0) (hx : Horizon X) :
    ρ (frontier (f ⁻¹' X)) = 0 := by
  apply measure_mono_null (hf.frontier_preimage_subset X)
  rcases hx with rfl|⟨a,b,rfl⟩|⟨a,rfl⟩|⟨a,rfl⟩
  · rw [frontier_univ,preimage_empty,measure_empty]
  · rcases lt_or_ge (a:ℝ) b with h|h
    · rw [frontier_Ioc h]
      have hi : ({(a:ℝ),(b:ℝ)} : Set ℝ) = {(a:ℝ)} ∪ {(b:ℝ)} := by ext x; simp [or_comm]
      rw [hi,preimage_union]
      exact measure_union_null (hz _) (hz _)
    · rw [Ioc_eq_empty_of_le h,frontier_empty,preimage_empty,measure_empty]
  · rw [frontier_Iic,hz]
  · rw [frontier_Ioi,hz]

theorem null_frontier_inter {A B : Set (ℝ × ℝ)}
    (ha : ρ (frontier A) = 0) (hb : ρ (frontier B) = 0) :
    ρ (frontier (A ∩ B)) = 0 :=
  measure_mono_null (frontier_inter_subset A B)
    (measure_union_null (measure_mono_null inter_subset_left ha)
      (measure_mono_null inter_subset_right hb))

theorem NoLines.rectangle (h : NoLines ρ) (hx : Horizon X) (hy : Horizon Y) :
    ρ (frontier (X ×ˢ Y)) = 0 := by
  have hv := null_frontier_mask continuous_fst h.vertical hx
  have hm : ∀ a : ℝ, ρ (Prod.snd ⁻¹' {a}) = 0 := by
    intro a
    have he : intercept 0 = Prod.snd := by funext p; simp [intercept]
    simpa only [he] using h.oblique 0 a
  exact null_frontier_inter hv (null_frontier_mask continuous_snd hm hy)

theorem NoLines.band (h : NoLines ρ) (hx : Horizon X) (s b r : ℝ) :
    ρ (frontier (Trace.band s b r X)) = 0 := by
  have hv := null_frontier_mask continuous_fst h.vertical hx
  apply null_frontier_inter (B := intercept s ⁻¹' Ioc (b-r) (b+r)) hv
  have ht : Continuous (intercept s) := by unfold intercept; fun_prop
  apply measure_mono_null (ht.frontier_preimage_subset (Ioc (b-r) (b+r)))
  rcases lt_or_ge (b-r) (b+r) with h'|h'
  · rw [frontier_Ioc h']
    have hi : ({b-r,b+r} : Set ℝ) = {b-r} ∪ {b+r} := by ext x; simp [or_comm]
    rw [hi,preimage_union]
    exact measure_union_null (h.oblique s _) (h.oblique s _)
  · rw [Ioc_eq_empty_of_le h',frontier_empty,preimage_empty,measure_empty]

theorem null_frontier_product [IsFiniteMeasure ρ] (hu : ρ (frontier U) = 0) :
    (ρ.prod ρ) (frontier (U ×ˢ U)) = 0 := by
  rw [frontier_prod_eq]
  apply measure_union_null <;> rw [Measure.prod_prod,hu] <;> simp

theorem strip_closed (s w : ℝ) : IsClosed (stripDirections s w) := by
  unfold stripDirections intercept
  exact isClosed_le (by fun_prop) (by fun_prop)

theorem closure_internal [IsFiniteMeasure ρ] (hu : ρ (frontier U) = 0)
    (s w : ℝ) : (ρ.prod ρ).real (closure ((U ×ˢ U) ∩ stripDirections s w)) =
      (ρ.prod ρ).real ((U ×ˢ U) ∩ stripDirections s w) := by
  have he : closure ((U ×ˢ U) ∩ stripDirections s w) ≤ᵐ[ρ.prod ρ]
      (U ×ˢ U) ∩ stripDirections s w := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (null_frontier_product hu)] with e he
    intro hh
    have ht := closure_inter_subset_inter_closure _ _ hh
    have hz : e ∈ interior (U ×ˢ U) := by
      by_contra hn
      exact he ⟨ht.1,hn⟩
    exact ⟨interior_subset hz,(strip_closed s w).closure_eq ▸ ht.2⟩
  exact congrArg ENNReal.toReal (le_antisymm (measure_mono_ae he) (measure_mono subset_closure))

end SampleScreen

end Trace
end Directions
