module

public import Directions.Reduction.Trace27ConeRate

/-!
# The angular Radon-Nikodym derivative through regular incidences
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

namespace CutKernel

open Filter Chord
open scoped Topology

variable {ρ : Measure (ℝ × ℝ)} {Λ : Measure ℝ} {X Y G : Set ℝ} {R s l : ℝ} {p : ℝ × ℝ}

def distanceMoment (ρ : Measure (ℝ × ℝ)) (R : ℝ) (Y : Set ℝ) (z : ViewPoint) :=
  ∫⁻ y in Y, ENNReal.ofReal |y-z.2.1| ∂field ρ R (view z)

def visible (ρ : Measure (ℝ × ℝ)) (R : ℝ) (Y : Set ℝ) :=
  (view ⁻¹' regular ρ R).indicator (distanceMoment ρ R Y)

theorem distanceMoment_meas (ρ : Measure (ℝ × ℝ)) [IsFiniteMeasure ρ] (R : ℝ)
    (hy : MeasurableSet Y) : Measurable (distanceMoment ρ R Y) := by
  have hk : Measurable (fun z => (field ρ R (view z)).restrict Y) :=
    restrict_meas ((field_meas ρ R).comp view_meas) hy
  have hf : Measurable (fun z : ViewPoint × ℝ => ENNReal.ofReal |z.2-z.1.2.1|) := by fun_prop
  exact variable_integral_meas hk hf

theorem visible_meas (ρ : Measure (ℝ × ℝ)) [IsFiniteMeasure ρ] (R : ℝ)
    (hy : MeasurableSet Y) : Measurable (visible ρ R Y) :=
  (distanceMoment_meas ρ R hy).indicator (view_meas (regular_meas _ _))

theorem cone_visible_ae [IsFiniteMeasure ρ] [IsFiniteMeasure Λ] (hr : 0 ≤ R)
    (hp : HorizontalBound ρ R) (ho : ObservationBound ρ Λ)
    (hl : DensityAt Λ s l) (hg : Apart X Y) (hy : Horizon Y) :
    ∀ᵐ p ∂column ρ X, ENNReal.ofReal (coneRate ρ Y (s,p)) = visible ρ R Y (s,p) := by
  filter_upwards [regular_or_infinite hr hp s X] with p he
  by_cases h : (s,p) ∈ view ⁻¹' regular ρ R
  · rw [visible,indicator_of_mem h]
    exact ordinary_rate hp hy ((regular_iff _ _ _ _).mp h)
  · rw [visible,indicator_of_notMem h]
    have hu := he.resolve_left h
    have ht := hu.empty_cone ho hl hg hp hr hy.meas p.1
    have hz : coneRate ρ Y (s,p) = 0 := by
      apply Tendsto.liminf_eq
      apply tendsto_const_nhds.congr'
      filter_upwards [precision_right.eventually ht] with n hn
      rw [aperture,hn,zero_div]
    rw [hz,ENNReal.ofReal_zero]

theorem angular_RN [IsFiniteMeasure ρ] [IsFiniteMeasure Λ] (hr : 0 ≤ R)
    (hp : HorizontalBound ρ R) (ho : ObservationBound ρ Λ)
    (hg : Apart X Y) (hx : MeasurableSet X) (hy : Horizon Y) :
    ∀ᵐ p ∂column ρ X, (angular ρ Y p).rnDeriv volume =ᵐ[volume]
      fun s : ℝ => visible ρ R Y (s,p) := by
  have ha : ∀ᵐ z ∂(column ρ X).prod volume,
      ENNReal.ofReal (coneRate ρ Y (z.2,z.1)) = visible ρ R Y (z.2,z.1) := by
    have hm := measurableSet_eq_fun (coneRate_meas ρ Y).ennreal_ofReal (visible_meas ρ R hy.meas)
    have ht : ∀ᵐ z ∂(volume : Measure ℝ).prod (column ρ X),
        ENNReal.ofReal (coneRate ρ Y z) = visible ρ R Y z := by
      apply (Measure.ae_prod_iff_ae_ae hm).mpr
      exact (lineDensity_ae Λ).mono fun _ h => cone_visible_ae hr hp ho h hg hy
    exact Measure.measurePreserving_swap.quasiMeasurePreserving.ae ht
  filter_upwards [Measure.ae_ae_of_ae_prod ha,
    ae_restrict_mem (μ := ρ) (measurable_fst hx)] with p he hp'
  filter_upwards [he,angular_rate_ae (ρ := ρ) hg hy.meas (p := p) hp',
    (angular ρ Y p).rnDeriv_lt_top volume] with s hv hd ht
  rw [hd,lineDensity,ENNReal.ofReal_toReal ht.ne] at hv
  exact hv

end CutKernel

end Trace
end Directions
