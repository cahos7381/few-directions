/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.LawMean

/-!
# Continuous observables of the empirical law, including shifts
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Average

open MeasureTheory Topology TopologicalSpace
variable {K : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

variable [Nonempty K] {Ω : Type*} [MeasurableSpace Ω] {T : Ω → Ω} {f : Ω → K}
  {μ : Measure Ω} [IsFiniteMeasure μ]

omit [MeasurableSpace Ω] in
theorem law_iterate (T : Ω → Ω) (f : Ω → K) (ω : Ω) (i : ℕ) :
    law T f (T^[i] ω) = law T f ω := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', law_invariant, ih]

variable {L : Type*} [MetricSpace L] [CompactSpace L] [MeasurableSpace L] [BorelSpace L]
  [Nonempty L] {h : Ω → L}

theorem law_factor (hT : MeasurePreserving T μ μ) (hf : Measurable f) (hh : Measurable h)
    (p : C(K, L)) (i : ℕ) (he : ∀ ω, p (f ω) = h (T^[i] ω)) :
    ∀ᵐ ω ∂μ, (law T f ω : Measure K).map p = (law T h ω : Measure L) := by
  filter_upwards [empirical hT hf, (hT.iterate i).quasiMeasurePreserving.ae (empirical hT hh)]
    with ω hx hy
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro b
  rw [integral_map_of_stronglyMeasurable p.continuous.measurable b.continuous.stronglyMeasurable]
  have h₁ := hx (b.toContinuousMap.comp p)
  have h₂ := hy b.toContinuousMap
  rw [law_iterate] at h₂
  refine tendsto_nhds_unique h₁ (h₂.congr' ?_)
  filter_upwards with n
  simp only [birkhoffAverage, birkhoffSum, Function.comp_apply, ContinuousMap.comp_apply,
    he, ← Function.iterate_add_apply, add_comm i]

omit [CompactSpace K] [Nonempty K] in
theorem diffuse_of_coordinates {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) [IsFiniteMeasure ν] (η : Measure K) (p : ℕ → Y → K)
    (hp : ∀ n, Measurable (p n)) (he : ∀ n, ν.map (p n) = η)
    (hd : ∀ i j, i ≠ j → ∀ᵐ y ∂ν, p i y ≠ p j y) :
    NullSingletonClass η := by
  constructor
  intro a
  let S : ℕ → Set Y := fun i => p i ⁻¹' {a}
  have hs (i : ℕ) : MeasurableSet (S i) := hp i (measurableSet_singleton a)
  have hm (i : ℕ) : ν (S i) = η {a} := by
    rw [← he i, Measure.map_apply (hp i) (measurableSet_singleton a)]
  have hd' : Pairwise (fun i j => AEDisjoint ν (S i) (S j)) := by
    intro i j hij
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hd i j hij] with y hy
    rintro ⟨h₁, h₂⟩
    exact hy ((show p i y = a from h₁).trans (show p j y = a from h₂).symm)
  by_contra h
  have heq := measure_iUnion₀ (f := S) hd' (fun i => (hs i).nullMeasurableSet)
  simp_rw [hm] at heq
  exact measure_ne_top ν _ (heq.trans (ENNReal.tsum_const_eq_top_of_ne_zero h))

/-- The whole one-sided orbit has a stationary joint empirical law. Its
coordinate marginals coincide and its coordinates are almost surely disjoint. -/
theorem law_diffuse (hT : MeasurePreserving T μ μ) (hf : Measurable f)
    (hd : ∀ᵐ ω ∂μ, Function.Injective fun i : ℕ => f (T^[i] ω)) :
    ∀ᵐ ω ∂μ, NullSingletonClass (law T f ω : Measure K) := by
  let _ := metrizableSpaceMetric (ℕ → K)
  let F : Ω → ℕ → K := fun ω i => f (T^[i] ω)
  have hF : Measurable F := Measurable.of_eval fun i => hf.comp (hT.iterate i).measurable
  let p : ℕ → C(ℕ → K, K) := fun i => ⟨fun x => x i, continuous_apply i⟩
  have he (i : ℕ) := law_factor hT hF hf (p i) i (fun _ => rfl)
  have ha (i j : ℕ) :
      ∀ᵐ ω ∂μ, i ≠ j → ∀ᵐ y ∂(law T F ω : Measure (ℕ → K)), y i ≠ y j := by
    by_cases hij : i = j
    · simp [hij]
    have ht : ∀ᵐ x ∂μ.map F, x i ≠ x j := by
      rw [ae_map_iff hF.aemeasurable]
      · exact hd.mono fun _ h => h.ne hij
      exact (measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)).compl
    exact (law_ae hT hF ht).mono fun _ h _ => h
  filter_upwards [ae_all_iff.mpr he, ae_all_iff.mpr fun i => ae_all_iff.mpr (ha i)]
    with ω hx hy
  exact diffuse_of_coordinates (law T F ω : Measure (ℕ → K)) _
    (fun i y => y i) measurable_pi_apply hx hy

end Directions.BandGap.Lift.Average
