module

public import Directions.Reduction.Trace27Normal

/-!
# Building finite real laws from their rational half-line masses
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

namespace CutKernel

open Filter

variable {F : ℚ → ℝ} {k R u : ℝ}

structure Valid (R k : ℝ) (F : ℚ → ℝ) : Prop where
  bound : 0 ≤ R
  total : 0 ≤ k
  limits : ∀ q, 0 ≤ F q ∧ F q ≤ k
  mono : Monotone F
  left : ∀ q : ℚ, (q:ℝ) < -R → F q = 0
  right : ∀ q : ℚ, R ≤ (q:ℝ) → F q = k
  rc : ∀ q : ℚ, ∀ u : ℝ, F q < u → ∃ r : ℚ, q < r ∧ F r < u

def pick (R : ℝ) (F : ℚ → ℝ) (u : ℝ) := ⨅ q : ℚ, if u ≤ F q then (q:ℝ) else R

theorem pick_meas (R : ℝ) (F : ℚ → ℝ) : Measurable (pick R F) := by
  apply Measurable.iInf
  intro q
  exact Measurable.ite measurableSet_Iic measurable_const measurable_const

theorem pick_iff (hf : Valid R k F) (hu : u ∈ Ioc 0 k) (q : ℚ) :
    pick R F u ≤ (q:ℝ) ↔ u ≤ F q := by
  constructor
  · intro hh
    by_contra! h
    obtain ⟨r,hr,ht⟩ := hf.rc q u h
    have hr' : (q:ℝ) < r := by exact_mod_cast hr
    have hu' : (r:ℝ) < R := by
      by_contra! hn
      exact (hf.right r hn ▸ ht : k < u).not_ge hu.2
    apply (hr'.trans_le _).not_ge hh
    apply le_ciInf
    intro y
    split_ifs with hy
    · have hi : r < y := lt_of_not_ge (fun h' => (hy.trans (hf.mono h')).not_gt ht)
      exact_mod_cast hi.le
    · exact hu'.le
  · intro h
    have hb : BddBelow (range (fun y : ℚ => if u ≤ F y then (y:ℝ) else R)) := by
      refine ⟨-R,?_⟩
      rintro _ ⟨y,rfl⟩
      dsimp only
      split_ifs with hy
      · by_contra! h'
        rw [hf.left y h'] at hy
        exact hu.1.not_ge hy
      · exact neg_le_self hf.bound
    exact (ciInf_le hb q).trans_eq (by simp only [ite_eq_left h])

def law (R k : ℝ) (F : ℚ → ℝ) :=
  (volume.restrict (Ioc 0 k)).map (pick R F)

instance finite_law (R k : ℝ) (F : ℚ → ℝ) : IsFiniteMeasure (law R k F) := by
  unfold law
  infer_instance

theorem law_total (hf : Valid R k F) : mass (law R k F) = k := by
  unfold mass law Measure.real
  rw [Measure.map_apply (pick_meas _ _) MeasurableSet.univ,preimage_univ,
    Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero,ENNReal.toReal_ofReal hf.total]

theorem law_cdf (hf : Valid R k F) (q : ℚ) : lineCDF (law R k F) q = F q := by
  have he : pick R F ⁻¹' Iic (q:ℝ) ∩ Ioc 0 k = Ioc 0 (F q) := by
    ext u
    constructor
    · rintro ⟨hh,hu⟩
      exact ⟨hu.1,(pick_iff hf hu q).mp hh⟩
    · intro hu
      have hk : u ∈ Ioc 0 k := ⟨hu.1,hu.2.trans (hf.limits q).2⟩
      exact ⟨(pick_iff hf hk q).mpr hu.2,hk⟩
  unfold lineCDF law Measure.real
  rw [Measure.map_apply (pick_meas _ _) measurableSet_Iic,
    Measure.restrict_apply (pick_meas _ _ measurableSet_Iic),he, Real.volume_Ioc,sub_zero,
    ENNReal.toReal_ofReal (hf.limits q).1]

theorem measurable_law {α : Type*} [MeasurableSpace α] {f : α → ℚ → ℝ} {m : α → ℝ}
    (R : ℝ) (hm : Measurable m) (hf : ∀ q, Measurable (fun z => f z q)) :
    Measurable (fun z => law R (m z) (f z)) := by
  have hp : Measurable (fun p : α × ℝ => pick R (f p.1) p.2) := by
    apply Measurable.iInf
    intro q
    exact Measurable.ite (measurableSet_le measurable_snd ((hf q).comp measurable_fst))
      measurable_const measurable_const
  apply Measure.measurable_of_measurable_coe
  intro X hx
  let W := {p : α × ℝ | pick R (f p.1) p.2 ∈ X} ∩
    ({p : α × ℝ | 0 < p.2} ∩ {p | p.2 ≤ m p.1})
  have hw : MeasurableSet W := (hp hx).inter
    ((measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (hm.comp measurable_fst)))
  have he : (fun z => law R (m z) (f z) X) = fun z => volume (Prod.mk z ⁻¹' W) := by
    ext z
    rw [law,Measure.map_apply (pick_meas _ _) hx,
      Measure.restrict_apply (pick_meas _ _ hx)]
    rfl
  rw [he]
  exact measurable_measure_prodMk_left hw

end CutKernel

end Trace
end Directions
