module

public import Directions.Reduction.Trace27Center

/-!
# Coordinates for separated chords and the area-preserving shear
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

abbrev Pair := (ℝ × ℝ) × (ℝ × ℝ)

variable {x v : ℝ × ℝ} {R T : ℝ}

def split (z : Pair) : Pair := ((z.1.1,z.2.1),(z.1.2,z.2.2))

theorem measurable_split : Measurable split := by unfold split; fun_prop

def len (x : ℝ × ℝ) := |x.2 - x.1|

def incline (x v : ℝ × ℝ) := (v.2-v.1)/(x.2-x.1)

def shift (x v : ℝ × ℝ) := v.1 - x.1 * incline x v

def area (x v : ℝ × ℝ) := x.2*v.1 - x.1*v.2

def box (x : ℝ × ℝ) := {v : ℝ × ℝ | len v < len x ∧ |area x v| < len x}

def shear (x v : ℝ × ℝ) : ℝ × ℝ := (v.2-v.1,shift x v)

def depth (T : ℝ) := Ioc (-T) T ×ˢ Ioc (-T) T

theorem len_pos (hx : x.2 ≠ x.1) : 0 < len x := abs_pos.mpr (sub_ne_zero.mpr hx)

theorem measurable_box (x : ℝ × ℝ) : MeasurableSet (box x) := by
  change MeasurableSet ({v | len v < len x} ∩ {v | |area x v| < len x})
  unfold len area
  apply MeasurableSet.inter <;> apply measurableSet_lt <;> fun_prop

theorem shift_identity (hx : x.2 ≠ x.1) (v : ℝ × ℝ) :
    shift x v = area x v / (x.2-x.1) := by
  unfold shift incline area
  field_simp [sub_ne_zero.mpr hx]
  ring

theorem box_iff (hx : x.2 ≠ x.1) :
    v ∈ box x ↔ |incline x v| < 1 ∧ |shift x v| < 1 := by
  unfold box
  simp only [mem_ofPred_eq,shift_identity hx,incline,abs_div,div_lt_one (show 0 < |x.2 - x.1| from len_pos hx)]
  rfl

theorem coordinates (hx : x.2 ≠ x.1) (v : ℝ × ℝ) :
    v.1 = shift x v + x.1 * incline x v ∧ v.2 = shift x v + x.2 * incline x v := by
  constructor
  · unfold shift; ring
  · unfold shift incline
    field_simp [sub_ne_zero.mpr hx]
    ring

theorem box_depth (hx : x.2 ≠ x.1) (h₁ : |x.1| ≤ R) (h₂ : |x.2| ≤ R)
    (ht : 1 + R ≤ T) : box x ⊆ depth T := by
  intro v hv
  obtain ⟨hu,hb⟩ := box_iff hx |>.mp hv
  have h (z : ℝ) (hz : |z| ≤ R) : shift x v + z * incline x v ∈ Ioc (-T) T := by
    have hw : |z * incline x v| ≤ R := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) hu.le).trans hz
    have hp := (abs_add_le _ _).trans_lt ((add_lt_add_of_lt_of_le hb hw).trans_le ht)
    exact ⟨(abs_lt.mp hp).1,(abs_lt.mp hp).2.le⟩
  obtain ⟨ha,hc⟩ := coordinates hx v
  exact ⟨ha.symm ▸ h x.1 h₁,hc.symm ▸ h x.2 h₂⟩

theorem variable_translation {f : ℝ → ℝ} (hf : Measurable f) :
    MeasurePreserving (fun z : ℝ × ℝ => (z.1,z.2-f z.1))
      ((volume : Measure ℝ).prod volume) ((volume : Measure ℝ).prod volume) := by
  have hm : Measurable (fun z : ℝ × ℝ => (z.1,z.2-f z.1)) := by fun_prop
  refine ⟨hm,?_⟩
  ext U hu
  rw [Measure.map_apply hm hu,Measure.prod_apply (hm hu),Measure.prod_apply hu]
  apply lintegral_congr
  intro u
  have hm' : Measurable (Prod.mk u : ℝ → ℝ × ℝ) := measurable_const.prodMk measurable_id
  exact (measurePreserving_sub_right volume (f u)).measure_preimage
    ((hu.preimage hm').nullMeasurableSet)

theorem shear_preserves (x : ℝ × ℝ) :
    MeasurePreserving (shear x) ((volume : Measure ℝ).prod volume)
      ((volume : Measure ℝ).prod volume) := by
  have hm : Measurable (fun u : ℝ => x.1*(u/(x.2-x.1))) := by fun_prop
  exact (variable_translation hm).comp
    (Measure.measurePreserving_swap.comp (measurePreserving_prod_sub volume volume))

end Chord

end Trace
end Directions
