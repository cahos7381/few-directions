module

public import Directions.Rotation.Volterra27Median
public import Directions.Reduction.Trace27Select

/-!
# Translating interval tests to a possibly nonzero median
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace Directions.Volterra

open Slab Trace

variable {γ p n : Measure ℝ} {a b c t L : ℝ}

abbrev translated (c : ℝ) (γ : Measure ℝ) := push 1 1 (-c) γ

theorem translated_mass (c : ℝ) (γ : Measure ℝ) :
    mass (translated c γ) = mass γ := by
  rw [translated,push_mass]
  norm_num

theorem translated_pass [IsFiniteMeasure γ] [IsFiniteMeasure p] [IsFiniteMeasure n]
    (ht : PassAt L γ p n t) :
    PassAt L (translated c γ) (translated c p) (translated c n) t := by
  obtain ⟨α,hα,hm,he⟩ := ht
  have : IsFiniteMeasure α := isFiniteMeasure_of_le _ hα
  obtain ⟨hle,hs⟩ := push_split (k := 1) (a := 1) (b := -c) hα
  rw [PassAt,translated,translated,translated,← push_plus]
  refine ⟨translated c α,hle,(translated_mass c α).trans hm,?_⟩
  rw [translated,hs,push_energy _ _ zero_le_one,push_energy _ _ zero_le_one,
    push_energy _ _ zero_le_one,push_energy _ _ zero_le_one]
  simpa using he

theorem translated_restrict (c : ℝ) (γ : Measure ℝ) (a b : ℝ) :
    (translated c γ).restrict (Ioo a b) = translated c (γ.restrict (Ioo (a+c) (b+c))) := by
  have hp : (fun x : ℝ => 1*x+ -c) ⁻¹' Ioo a b = Ioo (a+c) (b+c) := by
    ext x
    simp only [mem_preimage,mem_Ioo,one_mul]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  unfold translated push
  rw [Measure.restrict_smul,Measure.restrict_map (affine_measurable _ _) measurableSet_Ioo,hp]

theorem translated_tests [IsFiniteMeasure γ] (ht : IntervalTests L γ) (c : ℝ) :
    IntervalTests L (translated c γ) := by
  intro a b d e h r hr
  have hu : Disjoint (Ioo (a+c) (b+c)) (Ioo (d+c) (e+c)) := by
    refine disjoint_left.mpr ?_
    rintro x ⟨h₁,h₂⟩ ⟨h₃,h₄⟩
    exact disjoint_left.mp h (show x-c ∈ Ioo a b from ⟨by linarith,by linarith⟩)
      ⟨by linarith,by linarith⟩
  rw [translated_restrict,translated_restrict,translated_mass,translated_mass]
  exact translated_pass (ht _ _ _ _ hu _ hr)

theorem translated_value (γ : Measure ℝ) (c t : ℝ) :
    value (translated c γ) t = value γ (t+c) := by
  have h := push_value (k := 1) (b := -c) γ zero_le_one (t+c)
  simpa [translated] using h

theorem translated_radius (γ : Measure ℝ) (c : ℝ) :
    radius (translated c γ) = value γ c := by
  simpa [value,radius] using translated_value γ c 0

theorem translated_minimum [IsFiniteMeasure γ] (hi : Integrable (fun z : ℝ => z) γ)
    (hc : ∀ x, value γ c ≤ value γ x) : MinAtZero (translated c γ) := by
  intro t
  have h₁ : Integrable (fun x : ℝ => |1*x + -c - t|) γ := by
    simp only [one_mul]
    exact ((hi.add (integrable_const (-c))).sub (integrable_const t)).abs
  have h₂ : Integrable (fun x : ℝ => |1*x + -c|) γ := by
    simp only [one_mul]
    exact (hi.add (integrable_const (-c))).abs
  unfold translated push
  rw [one_smul,integral_map (affine_measurable _ _).aemeasurable
    (show Continuous (fun z : ℝ => |z-t| - |z|) by fun_prop).aestronglyMeasurable,
    MeasureTheory.integral_sub h₁ h₂]
  simp_rw [one_mul,← sub_eq_add_neg, sub_sub, abs_sub_comm _ (c+t), abs_sub_comm _ c]
  exact sub_nonneg.mpr (hc _)

end Directions.Volterra
