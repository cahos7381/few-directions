module

public import Directions.Rigidity.BandGapQuantileCut

/-!
# Simultaneous ordering and boundedness of the rational cuts
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter
open scoped Topology ENNReal

variable {α : Type} [MeasurableSpace α]
variable {η : Measure (α × ℝ)} {ν : Measure α}
variable {D : ℚ → α → ENNReal} {U : Set α} {a : α}
variable {L x y : ℝ} {r s : ℚ}


def OrderedCuts (D : ℚ → α → ENNReal) (L : ℝ) (a : α) :=
  (∀ r : ℚ, D r a ≤ 1) ∧ (∀ r s : ℚ, r ≤ s → D r a ≤ D s a) ∧
  (∀ r : ℚ, (r:ℝ) < L → D r a = 0)

structure CutLaw (η : Measure (α × ℝ)) (ν : Measure α)
    (D : ℚ → α → ENNReal) (L : ℝ) : Prop where
  meas : ∀ r, Measurable (D r)
  ordered : ∀ a, OrderedCuts D L a
  mass : ∀ U : Set α, MeasurableSet U → ∀ r : ℚ,
    (∫⁻ u in U, D r u ∂ν) = η (U ×ˢ Set.Iic (r:ℝ))

theorem cut_below (hb : ∀ᵐ z ∂η, L ≤ z.2) (hr : (r:ℝ) < L) :
    cutMeasure η r = 0 := by
  have hs : η (Prod.snd ⁻¹' Set.Iic (r:ℝ)) = 0 := by
    refine measure_mono_null ?_ (ae_iff.mp hb)
    exact fun _ hx => ((show _ ≤ (r:ℝ) from hx).trans_lt hr).not_ge
  rw [cutMeasure,Measure.restrict_eq_zero.mpr hs]
  simp

theorem ordered_cuts_ae [IsFiniteMeasure η] [IsFiniteMeasure ν]
    (h : η.fst ≤ ν) (hb : ∀ᵐ z ∂η, L ≤ z.2) :
    ∀ᵐ u ∂ν, OrderedCuts (cutDensity η ν) L u := by
  have hc : ∀ᵐ u ∂ν, ∀ r : ℚ, cutDensity η ν r u ≤ 1 :=
    ae_all_iff.mpr fun r => Measure.rnDeriv_le_one_of_le (cut_le h r)
  have hm : ∀ᵐ u ∂ν, ∀ r s : ℚ, r ≤ s → cutDensity η ν r u ≤ cutDensity η ν s u := by
    exact ae_all_iff.mpr fun _ => ae_all_iff.mpr fun _ =>
      ae_all_iff.mpr fun hrs => cut_density_mono h hrs
  have hz : ∀ᵐ u ∂ν, ∀ r : ℚ, (r:ℝ) < L → cutDensity η ν r u = 0 := by
    refine ae_all_iff.mpr fun r => ae_all_iff.mpr fun hr => ?_
    rw [cutDensity,cut_below hb hr]
    exact Measure.rnDeriv_zero ν
  exact hc.and (hm.and hz)

end BandGap

end Directions
