module

public import Directions.Reduction.Trace27Incident

/-!
# Open angular windows compute ordinary direction density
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

variable {ρ : Measure (ℝ × ℝ)} {η : Measure ℝ} {X Y : Set ℝ} {s m : ℝ} {p : ℝ × ℝ}

def openRate (η : Measure ℝ) (s h : ℝ) := η.real (Ioo (s-h) (s+h)) / (2*h)

theorem open_limit [IsFiniteMeasure η] (hd : DensityAt η s m) :
    Tendsto (openRate η s) (𝓝[>] 0) (𝓝 m) := by
  rw [tendsto_order]
  constructor
  · intro c hc
    have hn : Tendsto (fun x : ℝ => x*m) (𝓝[<] 1) (𝓝 m) := by
      simpa using ((show ContinuousAt (fun x : ℝ => x*m) 1 by fun_prop).tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 1)))
    obtain ⟨k,⟨h₀,h₁⟩,h₂⟩ := (((hn.eventually (eventually_gt_nhds hc)).and
      ((eventually_gt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds)).and
        eventually_mem_nhdsWithin).exists
    change k < 1 at h₂
    filter_upwards [(density_center hd h₁).eventually (eventually_gt_nhds h₀),
      eventually_mem_nhdsWithin] with h hh ht
    change 0 < h at ht
    apply lt_of_lt_of_le hh
    apply div_le_div_of_nonneg_right _ (by positivity)
    refine measureReal_mono ?_
    intro u hu
    have he : k*h < h := by simpa using mul_lt_mul_of_pos_right h₂ ht
    exact ⟨by linarith only [he,hu.1],by linarith only [he,hu.2]⟩
  · intro c hc
    have hu := density_center hd zero_lt_one
    rw [one_mul] at hu
    filter_upwards [hu.eventually (eventually_lt_nhds hc),eventually_mem_nhdsWithin]
      with h hh ht
    change 0 < h at ht
    apply lt_of_le_of_lt _ hh
    rw [densityWindow,one_mul]
    exact div_le_div_of_nonneg_right (measureReal_mono Ioo_subset_Ioc_self) (by positivity)

def angular (ρ : Measure (ℝ × ℝ)) (Y : Set ℝ) (p : ℝ × ℝ) :=
  (column ρ Y).map (slopeOf p)

instance angular_finite [IsFiniteMeasure ρ] (Y : Set ℝ) (p : ℝ × ℝ) :
    IsFiniteMeasure (angular ρ Y p) := by unfold angular; infer_instance

theorem slope_meas (p : ℝ × ℝ) : Measurable (slopeOf p) := by unfold slopeOf; fun_prop

theorem separated_ne (hg : Apart X Y) (hp : p.1 ∈ X) {q : ℝ × ℝ} (hq : q.1 ∈ Y) :
    q.1 ≠ p.1 := by
  obtain ⟨d,hd,hg⟩ := hg.symm
  exact sub_ne_zero.mp (abs_pos.mp (hd.trans_le (hg _ hq _ hp)))

theorem angular_cone (ρ : Measure (ℝ × ℝ)) (hg : Apart X Y) (hy : MeasurableSet Y)
    (hp : p.1 ∈ X) (s h : ℝ) :
    (angular ρ Y p).real (Ioo (s-h) (s+h)) =
      coneMass (column ρ Y) s (intercept s p) p.1 h := by
  unfold angular coneMass Measure.real column
  rw [Measure.map_apply (slope_meas p) measurableSet_Ioo,
    Measure.restrict_apply' (measurable_fst hy),Measure.restrict_apply' (measurable_fst hy)]
  congr 2
  ext q
  apply and_congr_left
  intro hq
  have he := separated_ne hg hp (q := q) hq
  change slopeOf p q ∈ Ioo (s-h) (s+h) ↔
    |intercept s q-intercept s p| < h*|q.1-p.1|
  rw [← div_lt_iff₀ (abs_pos.mpr (sub_ne_zero.mpr he)),← abs_div,← slopeOf_sub he,
    abs_lt,mem_Ioo]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> exact ⟨by linarith,by linarith⟩

end CutKernel

end Trace
end Directions
