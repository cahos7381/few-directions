module

public import Directions.Rigidity.Mantle27Frost

/-!
# A countable measure-dense family with null boundary
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle

open scoped symmDiff
variable {μ : Measure ℂ} [IsFiniteMeasure μ] {S T : Set ℂ} {ε : ℝ}

structure ContinuityMask (μ : Measure ℂ) (S : Set ℂ) : Prop where
  measurable : MeasurableSet S
  null : μ (frontier S) = 0

omit [IsFiniteMeasure μ] in
theorem ContinuityMask.compl (hs : ContinuityMask μ S) : ContinuityMask μ Sᶜ :=
  ⟨hs.measurable.compl,by rw [frontier_compl,hs.null]⟩

omit [IsFiniteMeasure μ] in
theorem ContinuityMask.inter (hs : ContinuityMask μ S) (ht : ContinuityMask μ T) :
    ContinuityMask μ (S ∩ T) :=
  ⟨hs.measurable.inter ht.measurable,
    measure_mono_null (frontier_inter_subset _ _) (measure_union_null
      (measure_mono_null inter_subset_left hs.null)
      (measure_mono_null inter_subset_right ht.null))⟩

omit [IsFiniteMeasure μ] in
theorem ContinuityMask.union (hs : ContinuityMask μ S) (ht : ContinuityMask μ T) :
    ContinuityMask μ (S ∪ T) :=
  ⟨hs.measurable.union ht.measurable,
    measure_mono_null (frontier_union_subset _ _) (measure_union_null
      (measure_mono_null inter_subset_left hs.null)
      (measure_mono_null inter_subset_right ht.null))⟩

omit [IsFiniteMeasure μ] in
theorem ContinuityMask.diff (hs : ContinuityMask μ S) (ht : ContinuityMask μ T) :
    ContinuityMask μ (S \ T) := by
  rw [sdiff_eq]
  exact hs.inter ht.compl

theorem continuity_level (μ : Measure ℂ) [IsFiniteMeasure μ] {f : ℂ → ℝ} (hf : Continuous f) :
    ∃ t ∈ Ioo (0:ℝ) 1, ContinuityMask μ {x | t < f x} := by
  have hn := (Measure.countable_meas_level_set_pos (μ := μ) hf.measurable).measure_zero volume
  have hp : volume (Ioo (0:ℝ) 1) ≠ 0 := by simp
  obtain ⟨t,ht,h⟩ := Set.not_subset.mp (fun h => hp (measure_mono_null h hn))
  refine ⟨t,ht,measurableSet_lt measurable_const hf.measurable,?_⟩
  have he : μ {x | f x = t} = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h)
  apply measure_mono_null _ he
  exact (frontier_lt_subset_eq continuous_const hf).trans (fun _ hx => Eq.symm hx)

theorem continuity_approx (μ : Measure ℂ) [IsFiniteMeasure μ] (hs : MeasurableSet S)
    (he : 0 < ε) : ∃ T, ContinuityMask μ T ∧ μ (S ∆ T) < ENNReal.ofReal ε := by
  have hε := half_pos he
  have hh := (ENNReal.ofReal_pos.mpr hε).ne'
  obtain ⟨K,hk,hK,h₁⟩ := hs.exists_isClosed_sdiff_lt (measure_ne_top μ _) hh
  obtain ⟨U,hu,hU,_,h₂⟩ := hs.exists_isOpen_sdiff_lt (measure_ne_top μ _) hh
  obtain ⟨f,hf,hg,_⟩ := exists_continuous_zero_one_of_isClosed hU.isClosed_compl hK
    (disjoint_left.mpr (fun _ hx hy => hx (hu (hk hy))))
  obtain ⟨t,ht,hm⟩ := continuity_level μ f.continuous
  let T := {x | t < f x}
  have hkt : K ⊆ T := fun _ hx => ht.2.trans_eq (hg hx).symm
  have htu : T ⊆ U := by
    intro x hx
    by_contra hn
    exact ht.1.not_ge ((show t < f x from hx).le.trans_eq (hf hn))
  refine ⟨T,hm,?_⟩
  rw [symmDiff_def]
  have hsub : S \ T ∪ T \ S ⊆ S \ K ∪ U \ S :=
    union_subset_union (sdiff_subset_sdiff Subset.rfl hkt) (sdiff_subset_sdiff htu Subset.rfl)
  apply (measure_mono hsub).trans_lt
  apply (measure_union_le _ _).trans_lt
  simpa only [← ENNReal.ofReal_add hε.le hε.le,add_halves] using ENNReal.add_lt_add h₁ h₂

theorem exists_continuity_dense (μ : Measure ℂ) [IsFiniteMeasure μ] :
    ∃ 𝒜 : Set (Set ℂ), 𝒜.Countable ∧ μ.MeasureDense 𝒜 ∧ ∀ S ∈ 𝒜, ContinuityMask μ S := by
  obtain ⟨𝒟,hcount,h𝒟⟩ := exists_countable_measureDense μ
  let : Countable 𝒟 := hcount.to_subtype
  choose F hF h using fun i : 𝒟 × ℕ =>
    continuity_approx μ (h𝒟.measurable _ i.1.property)
      (show (0:ℝ) < 1/((i.2:ℝ)+1) by positivity)
  have hall : ∀ S ∈ range F, ContinuityMask μ S := by
    rintro _ ⟨i,rfl⟩
    exact hF i
  refine ⟨range F,countable_range F,⟨fun _ hx => (hall _ hx).measurable,?_⟩,hall⟩
  intro S hs hμ ε hε
  obtain ⟨T,ht,h₁⟩ := h𝒟.approx S hs hμ _ (half_pos hε)
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt (half_pos hε)
  let i : 𝒟 × ℕ := (⟨T,ht⟩,n)
  have h₂ : μ (T ∆ F i) < ENNReal.ofReal (ε/2) :=
    (h i).trans_le (ENNReal.ofReal_le_ofReal hn.le)
  refine ⟨F i,mem_range_self _,(measure_symmDiff_le _ T _).trans_lt ?_⟩
  have he := (half_pos hε).le
  simpa only [← ENNReal.ofReal_add he he,add_halves] using ENNReal.add_lt_add h₁ h₂

end Directions.Mantle
