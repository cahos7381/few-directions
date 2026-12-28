module

public import Directions.Reduction.Trace27Raw

/-!
# Deleting rare slopes costs only the label mass times the central strip mass
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

namespace Chord

open Filter
open scoped Topology

variable {ρ : Measure (ℝ × ℝ)} {Λ γ : Measure ℝ} {s b h d R T : ℝ}
    {U : Set (ℝ × ℝ)} {E : Set ℝ} {p : Pair}

def missed (s b h : ℝ) (U : Set (ℝ × ℝ)) (E : Set ℝ) :=
  ((axes ⁻¹' U) ∩ window s b h) ∩ direction ⁻¹' E

def kept (s b h : ℝ) (U : Set (ℝ × ℝ)) (E : Set ℝ) :=
  (direction ⁻¹' Eᶜ).indicator (physical s b h U)

def trimmed (ρ : Measure (ℝ × ℝ)) (s b : ℝ) (U : Set (ℝ × ℝ)) (h : ℝ) (E : Set ℝ) :=
  (∫ p,kept s b h U E p ∂ρ.prod ρ) / (2*h)^2

theorem missed_meas (s b h : ℝ) (hu : MeasurableSet U) (he : MeasurableSet E) :
    MeasurableSet (missed s b h U E) :=
  ((measurable_axes hu).inter (measurable_window _ _ _)).inter (measurable_direction he)

theorem window_strip (hh : 0 < h) (hR : |p.1.1| ≤ R) (ht : 1+R ≤ T)
    (hw : p ∈ window s b h) : p.1 ∈ band s b (T*h) univ := by
  have he : intercept s p.1 - b = offset p - b + (direction p - s)*p.1.1 := by
    unfold offset intercept
    ring
  have hu : |(direction p-s)*p.1.1| ≤ h*R := by
    rw [abs_mul]
    exact mul_le_mul hw.1.le hR (abs_nonneg _) hh.le
  have hv : |intercept s p.1 - b| < T*h := by
    rw [he]
    apply lt_of_le_of_lt (abs_add_le _ _)
    linarith only [hw.2,hu,mul_le_mul_of_nonneg_right ht hh.le]
  rw [abs_lt] at hv
  exact ⟨trivial,by linarith only [hv.1],by linarith only [hv.2]⟩

theorem missed_bound [IsFiniteMeasure ρ] (ho : ObservationBound ρ Λ) (hp : HorizontalBound ρ R)
    (ht : 1+R ≤ T) (hh : 0 < h) (hu : MeasurableSet U) (hd : 0 < d)
    (hg : Gap d U) (he : MeasurableSet E) :
    (ρ.prod ρ).real (missed s b h U E) ≤ ρ.real (band s b (T*h) univ) * Λ.real E := by
  let A := band s b (T*h) univ
  let D := missed s b h U E
  have ha : MeasurableSet A := band_measurable MeasurableSet.univ
  have hm : MeasurableSet D := missed_meas _ _ _ hu he
  have hi : Integrable (fun p => ρ.real (Prod.mk p ⁻¹' D)) ρ := by
    have hf : Measurable (fun p => ρ.real (Prod.mk p ⁻¹' D)) :=
      (measurable_measure_prodMk_left hm).ennreal_toReal
    exact bounded_integrable hf (fun _ => measureReal_nonneg)
      (fun _ => measureReal_mono (subset_univ _))
  rw [real_product_fibers _ _ hm,← smul_eq_mul,← integral_indicator_const _ ha]
  apply integral_mono_ae hi ((integrable_const _).indicator ha)
  filter_upwards [ho,hp] with p hc hx
  by_cases hmem : p ∈ A
  · rw [indicator_of_mem hmem]
    refine (measureReal_mono ?_).trans (hc E he)
    intro q hq
    exact ⟨axis_ne hd hg hq.1.1,hq.2⟩
  · have hi' : Prod.mk p ⁻¹' D = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun q hq => hmem (window_strip hh hx ht hq.1.2)
    rw [indicator_of_notMem hmem,hi',measureReal_empty]

theorem deleted_le (hd : 0 < d) (hg : Gap d U) (s b h : ℝ) (E : Set ℝ) (p : Pair) :
    0 ≤ physical s b h U p - kept s b h U E p ∧
      physical s b h U p - kept s b h U E p ≤
        (missed s b h U E).indicator (fun _ => d⁻¹) p := by
  by_cases he : direction p ∈ E
  · have hn : p ∉ direction ⁻¹' Eᶜ := fun h => h he
    rw [kept,indicator_of_notMem hn,sub_zero]
    refine ⟨physical_nn _ _ _ _ _,?_⟩
    by_cases hx : p ∈ ((axes ⁻¹' U) ∩ window s b h)
    · rw [indicator_of_mem (show p ∈ missed s b h U E from ⟨hx,he⟩)]
      exact physical_le hd hg _ _ _ _
    · rw [physical,indicator_of_notMem hx,indicator_of_notMem
        (show p ∉ missed s b h U E from fun h => hx h.1)]
  · rw [kept,indicator_of_mem (show p ∈ direction ⁻¹' Eᶜ from he),sub_self,
      indicator_of_notMem (show p ∉ missed s b h U E from fun h => he h.2)]
    exact ⟨le_rfl,le_rfl⟩

end Chord

end Trace
end Directions
