module

public import Directions.Reduction.Mantle27Fibre

/-!
# Exact projection adjustment with optimal L¹ cost
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle

/-- Fraction to remove from an occupied layer. Applied to the complementary layer
it also gives the fraction of available capacity that should be added. -/
def remove (p q : ℝ) := if q < p then (p-q)/p else 0

def adjust (a p q : ℝ) := (1-remove p q) * a + remove (1-p) (1-q) * (1-a)

def adjustmentCost (a p q : ℝ) := remove p q * a + remove (1-p) (1-q) * (1-a)

variable {a p q : ℝ}

theorem remove_range (_hp : p ∈ Icc (0:ℝ) 1) (hq : q ∈ Icc (0:ℝ) 1) :
    remove p q ∈ Icc (0:ℝ) 1 := by
  unfold remove
  split
  next h =>
    have h₀ := hq.1.trans_lt h
    exact ⟨div_nonneg (sub_nonneg.mpr h.le) h₀.le,
      (div_le_one h₀).mpr (sub_le_self _ hq.1)⟩
  simp

private theorem complement_range (hp : p ∈ Icc (0:ℝ) 1) :
    1-p ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hp.2,sub_le_self _ hp.1⟩

theorem adjust_range (ha : a ∈ Icc (0:ℝ) 1)
    (hp : p ∈ Icc (0:ℝ) 1) (hq : q ∈ Icc (0:ℝ) 1) :
    adjust a p q ∈ Icc (0:ℝ) 1 := by
  have h₁ := complement_range (remove_range hp hq)
  have h₂ := remove_range (complement_range hp) (complement_range hq)
  have h₃ := complement_range ha
  refine ⟨add_nonneg (mul_nonneg h₁.1 ha.1) (mul_nonneg h₂.1 h₃.1),?_⟩
  exact (add_le_add (mul_le_of_le_one_left ha.1 h₁.2)
    (mul_le_of_le_one_left h₃.1 h₂.2)).trans (by linarith)

theorem adjust_exact (_hp : p ∈ Icc (0:ℝ) 1) (hq : q ∈ Icc (0:ℝ) 1) :
    adjust p p q = q := by
  unfold adjust remove
  rcases lt_trichotomy p q with h|h|h
  · have he : 1-q < 1-p := by linarith
    have hh : 0 < 1-p := sub_pos.mpr (h.trans_le hq.2)
    rw [ite_eq_right h.not_gt,ite_eq_left he,div_mul_cancel₀ _ hh.ne']
    ring
  · simp [h]
  have he : ¬ 1-q < 1-p := by linarith
  have hh := hq.1.trans_lt h
  rw [ite_eq_left h,ite_eq_right he,sub_mul,div_mul_cancel₀ _ hh.ne']
  ring

theorem adjust_abs (ha : a ∈ Icc (0:ℝ) 1)
    (hp : p ∈ Icc (0:ℝ) 1) (hq : q ∈ Icc (0:ℝ) 1) :
    |adjust a p q - a| = adjustmentCost a p q := by
  unfold adjust adjustmentCost
  rcases le_total p q with h|h
  · have h₀ : remove p q = 0 := by simp [remove,h.not_gt]
    have hn := mul_nonneg (remove_range (complement_range hp)
      (complement_range hq)).1 (complement_range ha).1
    rw [h₀,zero_mul,zero_add,sub_zero,one_mul,add_sub_cancel_left,abs_of_nonneg hn]
  have h₀ : remove (1-p) (1-q) = 0 := by
    simp only [remove,ite_eq_right (by linarith : ¬ 1-q < 1-p)]
  have hn := mul_nonneg (remove_range hp hq).1 ha.1
  rw [h₀,zero_mul,add_zero,add_zero,sub_mul,one_mul,sub_right_comm,sub_self,zero_sub,
    abs_neg,abs_of_nonneg hn]

variable {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    {μ : Measure Ω} {π : Ω → Y} {z : Ω → ℝ} {f r : Y → ℝ}

theorem Fraction.remove {ν : Measure Y} (hf : Fraction ν f) (hr : Fraction ν r) :
    Fraction ν (fun y => Mantle.remove (f y) (r y)) := by
  refine ⟨Measurable.ite (measurableSet_lt hr.measurable hf.measurable)
    ((hf.measurable.sub hr.measurable).div hf.measurable) measurable_const,?_⟩
  filter_upwards [hf.valid,hr.valid] with y hy hy'
  exact remove_range hy hy'

theorem Projects.adjust_exactly [IsFiniteMeasure μ] (h : Projects μ π z f)
    (hπ : Measurable π) (hz : Fraction μ z) (hf : Fraction (μ.map π) f)
    (hr : Fraction (μ.map π) r) :
    ∃ w, Fraction μ w ∧ Projects μ π w r ∧
      (∫ x, |w x - z x| ∂μ) = ∫ y, |f y - r y| ∂μ.map π := by
  let w := fun x => adjust (z x) (f (π x)) (r (π x))
  have ha := hf.remove hr
  have hb := hf.complement.remove hr.complement
  refine ⟨w,⟨?_,?_⟩,?_,?_⟩
  · exact ((ha.complement.pull hπ).measurable.mul hz.measurable).add
      ((hb.pull hπ).measurable.mul hz.complement.measurable)
  · filter_upwards [hz.valid,(hf.pull hπ).valid,(hr.pull hπ).valid] with x hx hy hy'
    exact adjust_range hx hy hy'
  · refine (h.mix hπ hz hf ha.complement hb).congr EventuallyEq.rfl ?_
    filter_upwards [hf.valid,hr.valid] with y hy hy'
    exact adjust_exact hy hy'
  have hd : Projects μ π (fun x => |w x-z x|) (fun y => |f y-r y|) := by
    refine (h.mix hπ hz hf ha hb).congr ?_ ?_
    · filter_upwards [hz.valid,(hf.pull hπ).valid,(hr.pull hπ).valid] with x hx hy hy'
      exact (adjust_abs hx hy hy').symm
    filter_upwards [hf.valid,hr.valid] with y hy hy'
    change adjustmentCost (f y) (f y) (r y) = |f y - r y|
    rw [← adjust_abs hy hy hy',adjust_exact hy hy',abs_sub_comm]
  exact hd.mass

end Directions.Mantle
