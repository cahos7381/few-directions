module

public import Directions.Reduction.Trace27Chord

/-!
# The exact Jacobian factor and vanishing boundaries in transverse fibers
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

namespace Chord

variable {x v : ℝ × ℝ} {R T : ℝ}

theorem shear_box (hx : x.2 ≠ x.1) :
    box x = shear x ⁻¹' (Ioo (-len x) (len x) ×ˢ Ioo (-1) 1) := by
  ext v
  change (len v < len x ∧ |area x v| < len x) ↔
    (v.2-v.1 ∈ Ioo (-len x) (len x) ∧ shift x v ∈ Ioo (-1) 1)
  rw [shift_identity hx,← show |(v.2-v.1)| < len x ↔ v.2-v.1 ∈ Ioo (-len x) (len x) from
    abs_lt,← show |area x v / (x.2-x.1)| < 1 ↔
      area x v / (x.2-x.1) ∈ Ioo (-1) 1 from abs_lt,
    abs_div,div_lt_one (show 0 < |x.2-x.1| from len_pos hx)]
  rfl

theorem box_area (hx : x.2 ≠ x.1) :
    ((volume : Measure ℝ).prod volume).real (box x) = 4 * len x := by
  have he := (shear_preserves x).measure_preimage
    ((measurableSet_Ioo (a := -len x) (b := len x)).prod
      (measurableSet_Ioo (a := (-1:ℝ)) (b := 1))).nullMeasurableSet
  rw [shear_box hx,Measure.real,he]
  change ((volume:Measure ℝ).prod volume).real
    (Ioo (-len x) (len x) ×ˢ Ioo (-1) 1) = _
  rw [measureReal_prod_prod,Real.volume_real_Ioo,Real.volume_real_Ioo,
    max_eq_left (by linarith only [len_pos hx]),max_eq_left (by norm_num)]
  ring

theorem clipped_area (hx : x.2 ≠ x.1) (h₁ : |x.1| ≤ R) (h₂ : |x.2| ≤ R)
    (ht : 1 + R ≤ T) :
    ((slabTime T).prod (slabTime T)).real (box x) = 4 * len x := by
  have hsub := box_depth hx h₁ h₂ ht
  unfold depth at hsub
  rw [slabTime,Measure.prod_restrict,measureReal_restrict_apply (measurable_box _),
    inter_eq_self_of_subset_left hsub,box_area hx]

theorem abs_level_null (μ : Measure ℝ) [NullSingletonClass μ] (a : ℝ) :
    μ {t | |t| = a} = 0 := by
  apply measure_mono_null _ (measure_union_null (measure_singleton a) (measure_singleton (-a)))
  intro t h
  change |t| = a at h
  rcases le_total 0 t with hp|hn
  · rw [abs_of_nonneg hp] at h
    exact Or.inl h
  · rw [abs_of_nonpos hn] at h
    exact Or.inr (show t = -a by linarith)

theorem edge_null (hx : x.2 ≠ x.1) (T : ℝ) :
    ((slabTime T).prod (slabTime T)) {v | len v = len x ∨ |area x v| = len x} = 0 := by
  let A := {t : ℝ | |t| = len x}
  let B := {t : ℝ | |t| = 1}
  have ha : MeasurableSet A := measurableSet_eq_fun continuous_abs.measurable measurable_const
  have hb : MeasurableSet B := measurableSet_eq_fun continuous_abs.measurable measurable_const
  have hn : ((volume:Measure ℝ).prod volume) (A ×ˢ univ ∪ univ ×ˢ B) = 0 := by
    apply measure_union_null
    · rw [Measure.prod_prod,show volume A = 0 from abs_level_null _ _,zero_mul]
    · rw [Measure.prod_prod,show volume B = 0 from abs_level_null _ _,mul_zero]
  have hu := (shear_preserves x).measure_preimage
    (((ha.prod MeasurableSet.univ).union (MeasurableSet.univ.prod hb)).nullMeasurableSet)
  rw [slabTime,Measure.prod_restrict]
  apply nonpos_iff_eq_zero.mp
  apply (Measure.restrict_le_self _).trans
  rw [← hn,← hu]
  apply measure_mono
  intro v hv
  rcases hv with he|he
  · exact Or.inl ⟨he,mem_univ _⟩
  · have h : |shift x v| = 1 := by
      rw [shift_identity hx,abs_div,he]
      exact div_self (len_pos hx).ne'
    exact Or.inr ⟨mem_univ _,h⟩

end Chord

end Trace
end Directions
