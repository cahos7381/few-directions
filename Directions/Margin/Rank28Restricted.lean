module

public import Directions.Margin.Rank28Law

/-!
# Ranks below a fixed cut have the restricted uniform law
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology ComplexConjugate

namespace Directions.Rank28

variable (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]

theorem map_lower {s : Set ℝ}
    (hs : ∀ x ∈ s, rank μ x ≤ μ.real s)
    (hs' : ∀ x, rank μ x < μ.real s → x ∈ s) :
    (μ.restrict s).map (rank μ) = volume.restrict (Ioc 0 (μ.real s)) := by
  apply Measure.ext_of_Iic
  intro t
  have hm : MeasurableSet (rank μ ⁻¹' Iic t) := (rank_mono μ).measurable measurableSet_Iic
  rw [Measure.map_apply (rank_mono μ).measurable measurableSet_Iic,
    Measure.restrict_apply hm,Measure.restrict_apply measurableSet_Iic]
  have he : Iic t ∩ Ioc 0 (μ.real s) = Ioc 0 (min t (μ.real s)) := by
    ext x
    simp only [mem_inter_iff,mem_Iic,mem_Ioc,le_min_iff]
    tauto
  rw [he,Real.volume_Ioc,sub_zero]
  rcases le_or_gt (μ.real s) t with h|h
  · have hsub : s ⊆ rank μ ⁻¹' Iic t := fun x hx => (hs x hx).trans h
    rw [inter_eq_self_of_subset_right hsub,min_eq_right h,Measure.real,
      ENNReal.ofReal_toReal (measure_ne_top μ s)]
  have hsub : rank μ ⁻¹' Iic t ⊆ s := fun x hx => hs' x (lt_of_le_of_lt hx h)
  rw [inter_eq_self_of_subset_left hsub,min_eq_left h.le]
  rcases le_or_gt 0 t with ht|ht
  · have hu := (measureReal_mono (μ:=μ) (subset_univ s)).trans_eq total
    exact ((congrArg ENNReal.ofReal (rank_law μ ⟨ht,h.le.trans hu⟩)).symm.trans
      (ENNReal.ofReal_toReal (measure_ne_top μ _))).symm
  have hz : rank μ ⁻¹' Iic t = ∅ :=
    eq_empty_iff_forall_notMem.mpr (fun x hx => ht.not_ge ((rank_mem μ x).1.trans hx))
  rw [hz,measure_empty,ENNReal.ofReal_of_nonpos ht.le]

theorem map_rank :
    μ.map (rank μ) = volume.restrict (Ioc (0:ℝ) 1) := by
  have h := map_lower μ (s:=univ) (fun x _ => (rank_mem μ x).2.trans_eq total.symm)
    (fun _ _ => mem_univ _)
  rwa [Measure.restrict_univ,total] at h

theorem map_left (u : ℝ) :
    (μ.restrict (Iic u)).map (rank μ) = volume.restrict (Ioc 0 (rank μ u)) := by
  exact map_lower μ (fun _ h => rank_mono μ h)
    (fun x h => le_of_not_gt (fun hu => h.not_ge (rank_mono μ hu.le)))

end Directions.Rank28
