module

public import Directions.Reduction.Trace27Gate

/-!
# The horizontal inverse-distance factor cancels the full fiber area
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

variable {ρ : Measure (ℝ × ℝ)} {γ : Measure ℝ} {s b a h d R T : ℝ} {U : Set (ℝ × ℝ)}
variable {x : ℝ × ℝ}

theorem readout_fiber (hx : x.2 ≠ x.1) (h₁ : |x.1| ≤ R) (h₂ : |x.2| ≤ R)
    (ht : 1 + R ≤ T) (U : Set (ℝ × ℝ)) :
    (∫ v,readout U (x,v) ∂(slabTime T).prod (slabTime T)) =
      U.indicator (fun _ => (4:ℝ)) x := by
  by_cases hu : x ∈ U
  · have he : (fun v => readout U (x,v)) =
        (box x).indicator (fun _ => (len x)⁻¹) := by
      ext v
      by_cases hv : v ∈ box x
      · rw [readout,indicator_of_mem (show (x,v) ∈ (Prod.fst ⁻¹' U) ∩ gate from ⟨hu,hv⟩),
          indicator_of_mem hv]
      · rw [readout,indicator_of_notMem
          (show (x,v) ∉ (Prod.fst ⁻¹' U) ∩ gate from fun h => hv h.2),indicator_of_notMem hv]
    rw [he,integral_indicator_const _ (measurable_box _),clipped_area hx h₁ h₂ ht,
      indicator_of_mem hu,smul_eq_mul,mul_assoc,mul_inv_cancel₀ (len_pos hx).ne',mul_one]
  · have he (v : ℝ × ℝ) : readout U (x,v) = 0 :=
      indicator_of_notMem (show (x,v) ∉ (Prod.fst ⁻¹' U) ∩ gate from fun h => hu h.1) _
    simp_rw [he]
    rw [integral_zero,indicator_of_notMem hu]

theorem target_integral [IsFiniteMeasure γ] [NullSingletonClass γ]
    (hb : InBox γ R) (ht : 1 + R ≤ T) (hu : MeasurableSet U) (hd : 0 < d) (hg : Gap d U) :
    (∫ p,readout U p ∂target γ T) = 4 * (γ.prod γ).real U := by
  have hi : Integrable (readout U) (target γ T) :=
    bounded_integrable (readout_meas hu) (readout_nn _) (readout_bound hd hg)
  rw [mul_comm,← smul_eq_mul,← integral_indicator_const (4:ℝ) hu]
  rw [target] at hi ⊢
  rw [integral_prod _ hi]
  apply integral_congr_ae
  have h₁ : ∀ᵐ x ∂γ.prod γ, x.1 ∈ Icc (-R) R := Measure.quasiMeasurePreserving_fst.ae hb
  have h₂ : ∀ᵐ x ∂γ.prod γ, x.2 ∈ Icc (-R) R := Measure.quasiMeasurePreserving_snd.ae hb
  filter_upwards [product_distinct,h₁,h₂] with x hx hm hn
  exact readout_fiber hx (abs_le.mpr hm) (abs_le.mpr hn) ht U

structure Test (γ : Measure ℝ) (U : Set (ℝ × ℝ)) : Prop where
  meas : MeasurableSet U
  separate : ∃ d : ℝ, 0 < d ∧ Gap d U
  continuity : (γ.prod γ) (frontier U) = 0

theorem test_limit [IsFiniteMeasure ρ] [IsFiniteMeasure γ] [NullSingletonClass γ]
    (hs : OrdinarySlice ρ s b γ) (hp : HorizontalBound ρ R)
    (ht : 1 + R ≤ T) (hu : Test γ U) :
    Tendsto (fun h => ∫ p,readout U p ∂joined (zoom ρ s b T h)) (𝓝[>] 0)
      (𝓝 (4 * (γ.prod γ).real U)) := by
  obtain ⟨d,hd,hg⟩ := hu.separate
  rw [← target_integral (ordinary_box hs hp) ht hu.meas hd hg]
  exact (joined_limit hs T).levels (readout_meas hu.meas) (readout_nn _)
    (readout_bound hd hg) (fun _ hz => readout_boundary hu.continuity T hz)

end Chord

end Trace
end Directions
