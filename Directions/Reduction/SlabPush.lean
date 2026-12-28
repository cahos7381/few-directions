module

public import Directions.Reduction.SlabProfile

/-!
# Concrete half-mass pushforwards on quantile intervals
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Slab

open scoped Classical Pointwise
variable {m t x q a b d z : ℝ}

open MeasureTheory
variable {μ ν γ α β : Measure ℝ}
variable {f g : ℝ → ℝ}

abbrev portion (f : ℝ → ℝ) (a b : ℝ) : Measure ℝ :=
  (1 / 2 : NNReal) • (volume.restrict (Set.Ioc a b)).map f

abbrev upper (f : ℝ → ℝ) (t : ℝ) := portion f t 1
abbrev lower (g : ℝ → ℝ) (t : ℝ) := portion (fun u => -g u) t 1

abbrev center (f g : ℝ → ℝ) (t : ℝ) :=
  portion (fun u => -g u) 0 t + portion f 0 t

abbrev slice (f g : ℝ → ℝ) := lower g 0 + upper f 0

theorem portion_law (hf : Measurable f) (t : ℝ) : Law (portion f t 1) f t := by
  intro h hc
  unfold portion
  rw [integral_smul_nnreal_measure, integral_map hf.aemeasurable hc.aestronglyMeasurable]
  simp only [NNReal.smul_def, smul_eq_mul, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
  unfold ranks
  ring

theorem portion_support (hf : Measurable f)
    (hw : ∀ u ∈ Set.Ioc a b, x ≤ f u ∧ f u ≤ z) : Within (portion f a b) x z := by
  apply Filter.Eventually.filter_mono (Measure.ae_smul_measure_le (1 / 2 : NNReal))
  rw [ae_map_iff hf.aemeasurable (show MeasurableSet {u : ℝ | x ≤ u ∧ u ≤ z}
    from measurableSet_Icc)]
  exact (ae_restrict_mem measurableSet_Ioc).mono hw

theorem portion_add (hf : Measurable f) (ha : 0 ≤ t) (hb : t ≤ 1) :
    portion f 0 1 = portion f t 1 + portion f 0 t := by
  have h : Set.Ioc (0 : ℝ) 1 = Set.Ioc 0 t ∪ Set.Ioc t 1 :=
    (Set.Ioc_union_Ioc_eq_Ioc ha hb).symm
  have hd : Disjoint (Set.Ioc (0 : ℝ) t) (Set.Ioc t 1) :=
    Set.Ioc_disjoint_Ioc.mpr ((min_le_left _ _).trans (le_max_right _ _))
  unfold portion
  rw [h, Measure.restrict_union hd measurableSet_Ioc, Measure.map_add _ _ hf, smul_add, add_comm]

theorem slice_add (hf : Monotone f) (hg : Monotone g) (ha : 0 ≤ t) (hb : t ≤ 1) :
    slice f g = lower g t + upper f t + center f g t := by
  unfold slice lower upper center
  rw [portion_add hf.measurable ha hb, portion_add (f := fun u => -g u) hg.measurable.neg ha hb,
    add_add_add_comm]

theorem portion_upper (hf : Monotone f) (he : f 1 ≤ 3 / 2) (t : ℝ) :
    Within (upper f t) (f t) (3 / 2) :=
  portion_support hf.measurable fun _ hu => ⟨hf hu.1.le, (hf hu.2).trans he⟩

theorem portion_lower (hg : Monotone g) (he : g 1 ≤ 3 / 2) (t : ℝ) :
    Within (lower g t) (-3 / 2) (-g t) :=
  portion_support (f := fun u => -g u) hg.measurable.neg fun _ hu =>
    ⟨by linarith [hg hu.2], neg_le_neg (hg hu.1.le)⟩

theorem portion_center (hf : Monotone f) (hg : Monotone g) (ho : 0 ≤ f 0 + g 0)
    (ht : 0 ≤ t) : Within (center f g t) (-g t) (f t) := by
  refine within_sum.mpr ⟨portion_support (f := fun u => -g u) hg.measurable.neg ?_,
    portion_support hf.measurable ?_⟩
  · intro u hu
    exact ⟨neg_le_neg (hg hu.2), by linarith [hg hu.1.le, hf ht]⟩
  · intro u hu
    exact ⟨by linarith [hf hu.1.le, hg ht], hf hu.2⟩

theorem concrete_profile (hf : Monotone f) (hg : Monotone g)
    (ho : 0 ≤ f 0 + g 0) (he : f 1 ≤ 3 / 2) (he' : g 1 ≤ 3 / 2)
    (hn : (∫ u in (0 : ℝ)..1, f u) = 1) (hn' : (∫ u in (0 : ℝ)..1, g u) = 1) :
    Profile (slice f g) f g := by
  have bp : Bounded (upper f 0) :=
    within_mono (portion_upper hf he 0) (by linarith [hg zero_le_one]) le_rfl
  have bn : Bounded (lower g 0) :=
    within_mono (portion_lower hg he' 0) le_rfl (by linarith [hf zero_le_one])
  have hp : Law (upper f 0) f 0 := portion_law hf.measurable _
  have hm : Law (lower g 0) (fun x => -g x) 0 :=
    portion_law (f := fun x => -g x) hg.measurable.neg _
  refine ⟨bounded_sum bn bp, ?_, ?_, hf, hg, ho, he, he', ?_⟩
  · unfold slice
    rw [mass_add, law_mass hp zero_le_one, law_mass hm zero_le_one]
    norm_num
  · have hp' := law_first hp zero_le_one
    have hm' := law_first hm zero_le_one
    rw [intervalIntegral.integral_neg, hn'] at hm'
    rw [hn] at hp'
    unfold first slice
    rw [integral_add_measure (moment_integrable bn) (moment_integrable bp)]
    change first (lower g 0) + first (upper f 0) = 0
    linarith
  · rw [average_integral hf hg, hn, hn']
    norm_num

theorem concrete_trim (h : Profile (slice f g) f g) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    Trim (slice f g) f g t :=
  ⟨upper f t, lower g t, center f g t, inferInstance, inferInstance, inferInstance,
    slice_add h.fmono h.gmono ht ht', portion_law h.fmono.measurable _,
    portion_law (f := fun x => -g x) h.gmono.measurable.neg _,
    f t, -g t, (profile_box h ht ht').2.2.2, portion_upper h.fmono h.fend t,
    portion_lower h.gmono h.gend t, portion_center h.fmono h.gmono h.order ht⟩

theorem concrete_passes (h : Profile (slice f g) f g) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hs : TestPair (slice f g) (upper f t) (lower g t)) :
    Passes (slice f g) f g t :=
  ⟨upper f t, lower g t, center f g t, inferInstance, inferInstance, inferInstance,
    slice_add h.fmono h.gmono ht ht', portion_law h.fmono.measurable _,
    portion_law (f := fun x => -g x) h.gmono.measurable.neg _,
    portion_upper h.fmono h.fend t, portion_lower h.gmono h.gend t,
    portion_center h.fmono h.gmono h.order ht, hs⟩

theorem concrete_failure (hf : Monotone f) (hg : Monotone g)
    (ho : 0 ≤ f 0 + g 0) (he : f 1 ≤ 3 / 2) (he' : g 1 ≤ 3 / 2)
    (hn : (∫ u in (0 : ℝ)..1, f u) = 1) (hn' : (∫ u in (0 : ℝ)..1, g u) = 1) :
    ∃ r : ℝ, (r = 0 ∨ r ∈ Set.Ico (1 / 2 : ℝ) 1) ∧
      ¬TestPair (slice f g) (upper f r) (lower g r) := by
  have h := concrete_profile hf hg ho he he' hn hn'
  by_contra! hh
  exact obstruction h
    (concrete_passes h le_rfl zero_le_one (hh _ (.inl rfl)))
    (concrete_trim h (by norm_num) (by norm_num))
    (fun r hr hr' => concrete_passes h (by linarith) hr'.le (hh _ (.inr ⟨hr, hr'⟩)))

end Slab

end Directions
