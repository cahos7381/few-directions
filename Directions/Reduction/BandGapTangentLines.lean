module

public import Directions.Reduction.BandGapTangentLawReverse

/-!
# Every affine line in the plane has zero mass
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

/-- The full real line through p with direction code d if d is a unit. -/
def rayLine (p d : ℂ) := {z | z-p = d * conj (z-p)}

theorem rayLine_closed (p d : ℂ) : IsClosed (rayLine p d) :=
  isClosed_eq (continuous_id.sub continuous_const)
    (continuous_const.mul (continuous_conj.comp (continuous_id.sub continuous_const)))

theorem rayLine_code {p d z : ℂ} (hz : z ≠ p) :
    z ∈ rayLine p d ↔ code (z-p) = d := by
  have hn : conj (z-p) ≠ 0 := by simpa only [map_ne_zero] using sub_ne_zero.mpr hz
  exact (div_eq_iff hn).symm

theorem rayLine_move {p d y z : ℂ} (hy : y ∈ rayLine p d) :
    z ∈ rayLine p d ↔ z ∈ rayLine y d := by
  change y-p = d * conj (y-p) at hy
  change z-p = d * conj (z-p) ↔ z-y = d * conj (z-y)
  rw [show z-y = z-p-(y-p) by ring, map_sub _ (z-p) (y-p), mul_sub, ← hy]
  exact sub_left_inj.symm

theorem line_target (p d : ℂ) : Observable ((rayLine p d)ᶜ ×ˢ rayLine p d) := by
  constructor
  · intro e he h
    exact he.1 (h.symm ▸ he.2)
  intro e he f hf hx heq
  by_contra h
  have hn : f.2 ≠ e.2 := Ne.symm h
  rw [← hx] at heq
  have hd := (rayLine_code hn).mp ((rayLine_move he.2).mp hf.2)
  have hv := (same_code_transfer hn heq).symm.trans hd
  have hne : e.1 ≠ e.2 := fun h' => he.1 (h'.symm ▸ he.2)
  exact he.1 ((rayLine_move he.2).mpr ((rayLine_code hne).mpr ((code_sub_swap _ _).trans hv)))

theorem line_null [NullSingletonClass μ] (ho : NoReconstruction μ)
    (hb : ∀ᵐ z ∂μ, ‖z‖ ≤ B)
    (hz : (∫ z, z ∂μ) = 0) (hi : (∫ z, z ^ 2 ∂μ) = 0)
    (p d : ℂ) : μ (rayLine p d) = 0 := by
  have hm := (rayLine_closed p d).measurableSet
  have hh := observable_measurable ho (hm.compl.prod hm) (line_target p d)
  rw [Measure.prod_prod] at hh
  rcases mul_eq_zero.mp hh with h|h
  · exfalso
    apply no_single_view hb hz hi p d
    have ha : ∀ᵐ z ∂μ, z ∈ rayLine p d := mem_ae_iff.mpr h
    filter_upwards [ha, μ.ae_ne p] with z hz hn
    exact (rayLine_code hn).mp hz
  exact h

end BandGap

end Directions
