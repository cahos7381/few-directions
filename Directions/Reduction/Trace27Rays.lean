module

public import Directions.Reduction.Trace27Angular

/-!
# Ordinary slope data provide the two oriented ray derivatives
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

open Filter

variable {ρ : Measure (ℝ × ℝ)} {ν Λ : Measure ℝ} {s k l : ℝ} {X Y W : Set ℝ}

def originSlope (p : ℝ × ℝ) := p.2 / p.1

def slopeProjection (ρ : Measure (ℝ × ℝ)) (X : Set ℝ) :=
  (ρ.restrict (Prod.fst ⁻¹' X)).map originSlope

instance finite_slopeProjection [IsFiniteMeasure ρ] (X : Set ℝ) :
    IsFiniteMeasure (slopeProjection ρ X) := by unfold slopeProjection; infer_instance

def RayData (ρ : Measure (ℝ × ℝ)) (s k : ℝ) (ν : Measure ℝ) : Prop :=
  ∀ X, Horizon X → DensityAt (slopeProjection ρ X) s (k * ν.real X)

def NoCenterLines (ρ : Measure (ℝ × ℝ)) : Prop :=
  (∀ᵐ p ∂ρ, p.1 ≠ 0) ∧ ∀ u : ℝ, ∀ᵐ p ∂ρ, originSlope p ≠ u

theorem slopeProjection_apply (ρ : Measure (ℝ × ℝ)) (X : Set ℝ) (hw : MeasurableSet W) :
    (slopeProjection ρ X).real W = ρ.real {p | originSlope p ∈ W ∧ p.1 ∈ X} := by
  have hm : Measurable originSlope := by unfold originSlope; fun_prop
  unfold slopeProjection Measure.real
  rw [Measure.map_apply hm hw,Measure.restrict_apply (hm hw)]
  rfl

theorem tilted_cdf (ρ : Measure (ℝ × ℝ)) (s u : ℝ) (X : Set ℝ) :
    lineCDF (tilted ρ s X) u = ρ.real {p | tilt s p ≤ u ∧ p.1 ∈ X} := by
  have hm : Measurable (tilt s) := by unfold tilt intercept; fun_prop
  unfold lineCDF tilted Measure.real
  rw [Measure.map_apply hm measurableSet_Iic,Measure.restrict_apply (hm measurableSet_Iic)]
  rfl

theorem tilted_cdf_union [IsFiniteMeasure ρ] (s u : ℝ) (hd : Disjoint X Y)
    (hy : MeasurableSet Y) : lineCDF (tilted ρ s (X ∪ Y)) u =
    lineCDF (tilted ρ s X) u + lineCDF (tilted ρ s Y) u := by
  let F := fun Z : Set ℝ => {p : ℝ × ℝ | tilt s p ≤ u ∧ p.1 ∈ Z}
  have hm : Measurable (tilt s) := by unfold tilt intercept; fun_prop
  have he : F (X ∪ Y) = F X ∪ F Y := by
    ext p
    exact and_or_left
  have ht : Disjoint (F X) (F Y) := disjoint_left.mpr fun _ hx hy' =>
    disjoint_left.mp hd hx.2 hy'.2
  have hn : MeasurableSet (F Y) := (hm measurableSet_Iic).inter (measurable_fst hy)
  rw [tilted_cdf,tilted_cdf,tilted_cdf]
  exact (congrArg ρ.real he).trans (measureReal_union ht hn)

theorem tilted_pos (ρ : Measure (ℝ × ℝ)) (s u : ℝ) (hp : X ⊆ Ioi 0) :
    lineCDF (tilted ρ s X) u = lineCDF (slopeProjection ρ X) (s+u) := by
  rw [tilted_cdf,lineCDF,slopeProjection_apply _ _ measurableSet_Iic]
  congr 1
  ext p
  by_cases hx : p.1 ∈ X
  · have hp' : 0 < p.1 := hp hx
    have he : tilt s p = originSlope p - s := by
      unfold tilt intercept originSlope
      rw [abs_of_pos hp']
      field_simp
    simp only [mem_ofPred_eq,he,hx,and_true,mem_Iic]
    constructor <;> intro h <;> linarith
  · simp [hx]

theorem tilted_neg [IsFiniteMeasure ρ] (ho : NoCenterLines ρ) (s u : ℝ)
    (hn : X ⊆ Iic 0) :
    lineCDF (tilted ρ s X) u =
      mass (slopeProjection ρ X) - lineCDF (slopeProjection ρ X) (s-u) := by
  rw [tilted_cdf,← upper_tail_eq,slopeProjection_apply _ _ measurableSet_Ioi]
  apply measureReal_congr
  filter_upwards [ho.1,ho.2 (s-u)] with p hp hu
  by_cases hx : p.1 ∈ X
  · have hp' : p.1 < 0 := lt_of_le_of_ne (hn hx) hp
    have he : tilt s p = s - originSlope p := by
      unfold tilt intercept originSlope
      rw [abs_of_neg hp']
      field_simp
      ring
    simp only [he,hx,and_true,mem_Ioi]
    constructor
    · intro h
      exact lt_of_le_of_ne (by linarith) hu.symm
    · intro h
      linarith
  · simp [hx]

theorem RayData.tilt [IsFiniteMeasure ρ] [IsFiniteMeasure ν]
    (h : RayData ρ s k ν) (ho : NoCenterLines ρ) : TiltData ρ s k ν := by
  intro X hx
  let Y := X ∩ Iic 0
  let Z := X ∩ Ioi 0
  have hy : Horizon Y := by simpa [Y] using hx.lower 0
  have hz : Horizon Z := by simpa [Z] using hx.upper 0
  have hm := h Y hy
  have hp := h Z hz
  have hm' : HasDerivAt (lineCDF (slopeProjection ρ Y)) (k*ν.real Y) (s-0) := by simpa using hm
  have hp' : HasDerivAt (lineCDF (slopeProjection ρ Z)) (k*ν.real Z) (s+0) := by simpa using hp
  have hd := ((hm'.comp 0 ((hasDerivAt_id' 0).const_sub s)).const_sub
    (mass (slopeProjection ρ Y))).add (hp'.comp 0 ((hasDerivAt_id' 0).const_add s))
  have hu : Disjoint Y Z := (mask_partition X 0).2
  have he : X = Y ∪ Z := (mask_partition X 0).1
  have hf : lineCDF (tilted ρ s X) = fun u =>
      mass (slopeProjection ρ Y) - lineCDF (slopeProjection ρ Y) (s-u)
        + lineCDF (slopeProjection ρ Z) (s+u) := by
    funext u
    rw [he,tilted_cdf_union s u hu hz.meas,tilted_neg ho s u (show Y ⊆ Iic 0 from inter_subset_right),
      tilted_pos ρ s u (show Z ⊆ Ioi 0 from inter_subset_right)]
  rw [DensityAt,hf,he,measureReal_union hu hz.meas,mul_add]
  simp only [Function.comp_def,mul_neg_one,neg_neg,mul_one] at hd
  exact hd

theorem ray_trace [IsFiniteMeasure ρ] [IsFiniteMeasure Λ] [IsProbabilityMeasure ν]
    (ho : ObservationBound ρ Λ) (hs : PlaneScreen ρ Λ) (hl : DensityAt Λ s l)
    (h₀ : NoCenterLines ρ) (ht : RayData ρ s k ν) (hz : ν {0} = 0) (hk : 0 < k) :
    Integrable (fun x : ℝ => |x|⁻¹) ν ∧ OrdinarySlice ρ s 0 (radial k ν) :=
  angular_trace ho hs hl (ht.tilt h₀) hz hk

end Trace
end Directions
