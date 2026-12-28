module

public import Directions.Reduction.Trace27Finite

/-!
# Transverse secants as finite horizontal measures
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

open Filter
open scoped Topology

variable {ρ : Measure (ℝ × ℝ)} {γ : Measure ℝ} {s b h m : ℝ} {X : Set ℝ}

def segmentOf (b h : ℝ) := Ioc (min b (b+h)) (max b (b+h))

def along (ρ : Measure (ℝ × ℝ)) (s b h : ℝ) :=
  (ρ.restrict (intercept s ⁻¹' segmentOf b h)).map Prod.fst

instance finite_along [IsFiniteMeasure ρ] (s b h : ℝ) : IsFiniteMeasure (along ρ s b h) := by
  unfold along
  infer_instance

theorem along_apply (ρ : Measure (ℝ × ℝ)) (s b h : ℝ) (hx : MeasurableSet X) :
    (along ρ s b h).real X = (projected ρ s X).real (segmentOf b h) := by
  unfold along projected segmentOf Measure.real
  rw [Measure.map_apply measurable_fst hx, Measure.restrict_apply (measurable_fst hx),
    Measure.map_apply (intercept_measurable _) measurableSet_Ioc,
    Measure.restrict_apply (intercept_measurable _ measurableSet_Ioc),inter_comm]

theorem secant_real [IsFiniteMeasure γ] (b h : ℝ) :
    h⁻¹ • (lineCDF γ (b+h) - lineCDF γ b) = γ.real (segmentOf b h) / |h| := by
  rw [smul_eq_mul,inv_mul_eq_div]
  unfold segmentOf
  rcases le_total 0 h with hp|hp
  · have hu : b ≤ b+h := by linarith
    rw [min_eq_left hu,max_eq_right hu,lineCDF_Ioc hu,abs_of_nonneg hp]
  · have hu : b+h ≤ b := by linarith
    rw [min_eq_right hu,max_eq_left hu,lineCDF_Ioc hu,abs_of_nonpos hp,div_neg,← neg_div,neg_sub]

theorem density_along [IsFiniteMeasure ρ] (hx : MeasurableSet X) :
    DensityAt (projected ρ s X) b m ↔
      Tendsto (fun h => (along ρ s b h).real X / |h|) (𝓝[≠] 0) (𝓝 m) := by
  rw [DensityAt,hasDerivAt_iff_tendsto_slope_zero]
  simp only [secant_real,along_apply _ _ _ _ hx]

theorem along_le_band [IsFiniteMeasure ρ] (hx : MeasurableSet X) (hh : h ≠ 0) :
    (along ρ s b h).real X / |h| ≤ 2 * bandMass ρ s b X |h| := by
  have hp := abs_pos.mpr hh
  have ht : segmentOf b h ⊆ Ioc (b-|h|) (b+|h|) := by
    apply Ioc_subset_Ioc
    · exact le_min (by linarith) (by linarith [neg_le_abs h])
    · exact max_le (by linarith) (by linarith [le_abs_self h])
  rw [along_apply _ _ _ _ hx, bandMass, ← projected_apply]
  apply (div_le_div_of_nonneg_right (measureReal_mono ht) hp.le).trans_eq
  field_simp

theorem split_tails [IsFiniteMeasure γ] (hx : MeasurableSet X) (t : PositiveRat) :
    |γ.real X - (γ.real (X ∩ tailMinus t) + γ.real (X ∩ tailPlus t))| ≤
      γ.real (centralIoc t) := by
  let Y := (X ∩ tailMinus t) ∪ (X ∩ tailPlus t)
  have he : Disjoint (X ∩ tailMinus t) (X ∩ tailPlus t) := by
    apply disjoint_left.mpr
    intro x h₁ h₂
    have h₃ : x ≤ -(t.val:ℝ) := h₁.2
    have h₄ : (t.val:ℝ) < x := h₂.2
    linarith only [h₃,h₄,t.property]
  have hi : Y ⊆ X := union_subset inter_subset_left inter_subset_left
  have hm : MeasurableSet Y := (hx.inter (horizon_minus t).meas).union
    (hx.inter (horizon_plus t).meas)
  have ht : X \ Y ⊆ centralIoc t := by
    intro x h
    exact ⟨lt_of_not_ge (fun hn => h.2 (Or.inl ⟨h.1,hn⟩)),
      le_of_not_gt (fun hn => h.2 (Or.inr ⟨h.1,hn⟩))⟩
  rw [← measureReal_union he (hx.inter (horizon_plus t).meas), ← measureReal_sdiff hi hm,
    abs_of_nonneg measureReal_nonneg]
  exact measureReal_mono ht

end Trace
end Directions
