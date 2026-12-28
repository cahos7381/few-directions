module

public import Directions.Rigidity.Mantle27Blanket

/-!
# Selecting heights from rational lower levels without a liminf interchange
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle


variable {μ : Measure ℝ} {U E : Set ℝ} {s q t T : ℝ} {D : ℝ → ℝ → ℝ}

def heightLevel (U : Set ℝ) (D : ℝ → ℝ → ℝ) (q t : ℝ) :=
  U ∩ ⋂ h : ℚ, ⋂ (_ : (h:ℝ) ∈ Ioo 0 t), {s | q ≤ D s h}

def LevelControl (μ : Measure ℝ) (U : Set ℝ) (D : ℝ → ℝ → ℝ) : Prop :=
  ∀ {E : Set ℝ} {q t : ℝ}, MeasurableSet E → E ⊆ U → 0 < q → 0 < t →
    (∀ s ∈ E, ∀ h ∈ Ioo (0:ℝ) t, q ≤ D s h) → Blanket μ U E q

theorem heightLevel_measurable (hu : IsOpen U) (hm : ∀ h ∈ Ioo (0:ℝ) T,
    Measurable (fun s => D s h)) (q : ℝ) (ht : t ≤ T) :
    MeasurableSet (heightLevel U D q t) := by
  apply hu.measurableSet.inter
  exact MeasurableSet.iInter fun h => MeasurableSet.iInter fun hh =>
    measurableSet_le measurable_const (hm h ⟨hh.1,hh.2.trans_le ht⟩)

theorem heightLevel_real (hc : ∀ s ∈ U, ContinuousOn (D s) (Ioo 0 T)) (ht : t ≤ T)
    (hs : s ∈ heightLevel U D q t) : ∀ h ∈ Ioo (0:ℝ) t, q ≤ D s h := by
  intro h hh
  by_contra! hb
  have hcont := (hc s hs.1).continuousAt
    (isOpen_Ioo.mem_nhds (show h ∈ Ioo 0 T from ⟨hh.1,hh.2.trans_le ht⟩))
  obtain ⟨V,hsub,hopen,hmem⟩ := mem_nhds_iff.mp
    (inter_mem (isOpen_Ioo.mem_nhds hh) (hcont.tendsto (gt_mem_nhds hb)))
  obtain ⟨p,hp⟩ := Rat.denseRange_cast.exists_mem_open hopen ⟨h,hmem⟩
  exact (not_lt_of_ge (mem_iInter.mp (mem_iInter.mp hs.2 p) (hsub hp).1)) (hsub hp).2

theorem LevelControl.small [IsFiniteMeasure μ] (hd : LevelControl μ U D)
    (hu : IsOpen U) (hT : 0 < T)
    (hm : ∀ h ∈ Ioo (0:ℝ) T, Measurable (fun s => D s h))
    (hc : ∀ s ∈ U, ContinuousOn (D s) (Ioo 0 T)) :
    ∀ᵐ s : ℝ, s ∈ U → ∀ ε : ℝ, 0 < ε →
      ∃ h ∈ Ioo (0:ℝ) ε, D s h < (μ.rnDeriv volume s).toReal + ε := by
  have hb : ∀ᵐ s : ℝ, ∀ q t : ℚ, 0 < (q:ℝ) → 0 < (t:ℝ) → (t:ℝ) ≤ T →
      s ∈ U → s ∈ heightLevel U D q t → (q:ℝ) ≤ (μ.rnDeriv volume s).toReal := by
    refine ae_all_iff.mpr fun q => ae_all_iff.mpr fun t =>
      ae_all_iff.mpr fun hq => ae_all_iff.mpr fun ht => ae_all_iff.mpr fun ht' => ?_
    have he := heightLevel_measurable hu hm q ht'
    exact (hd he inter_subset_left hq ht
      (fun _ hs => heightLevel_real hc ht' hs)).ae hu he
  filter_upwards [hb] with s hs hs' ε he
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn
    (lt_add_of_pos_right (μ.rnDeriv volume s).toReal he)
  obtain ⟨t,ht,ht'⟩ := exists_rat_btwn (lt_min he hT)
  by_contra! hn
  refine hq.not_ge (hs q t (ENNReal.toReal_nonneg.trans_lt hq) ht
    (ht'.trans_le (min_le_right _ _)).le hs' ⟨hs',?_⟩)
  exact mem_iInter.mpr fun h => mem_iInter.mpr fun hh =>
    hq'.le.trans (hn h ⟨hh.1,hh.2.trans (ht'.trans_le (min_le_left _ _))⟩)

theorem LevelControl.sequence [IsFiniteMeasure μ] (hd : LevelControl μ U D)
    (hu : IsOpen U) (hT : 0 < T)
    (hm : ∀ h ∈ Ioo (0:ℝ) T, Measurable (fun s => D s h))
    (hc : ∀ s ∈ U, ContinuousOn (D s) (Ioo 0 T)) :
    ∀ᵐ s : ℝ, s ∈ U → ∃ h : ℕ → ℝ, Tendsto h atTop (𝓝[>] 0) ∧
      ∀ n, 0 < h n ∧ D s (h n) < (μ.rnDeriv volume s).toReal + 1/((n:ℝ)+1) := by
  filter_upwards [hd.small hu hT hm hc] with s hs hx
  choose h hh he using fun n : ℕ => hs hx (1/((n:ℝ)+1)) (by positivity)
  refine ⟨h,?_,fun n => ⟨(hh n).1,he n⟩⟩
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_,Eventually.of_forall (fun n => (hh n).1)⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat (fun n => (hh n).1.le) (fun n => (hh n).2.le)

end Directions.Mantle
