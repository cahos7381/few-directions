module

public import Lift30.Local.LocalFlagCode
/-!
# A stationary flag avoids all realized directions

Finite multiplicity is more than needed. An almost-sure upper bound on
the hit times, depending on the sample, suffices.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
namespace Directions.BandGap.Lift

variable {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z] {T : Ω → Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ]

theorem stationary_hits_empty (hT : MeasurePreserving T μ μ) {A : ℤ → Set Ω}
    (hA : ∀ j, MeasurableSet (A j))
    (he : ∀ j, ∀ᵐ ω ∂μ, T ω ∈ A j ↔ ω ∈ A (j+1))
    (hb : ∀ᵐ ω ∂μ, BddAbove {j | ω ∈ A j}) :
    ∀ᵐ ω ∂μ, ∀ j, ω ∉ A j := by
  have hp (j : ℤ) : μ (A (j+1)) = μ (A j) := by
    refine Eq.trans ?_ (hT.measure_preimage (hA j).nullMeasurableSet)
    exact measure_congr ((he j).mono fun _ hx => hx.symm)
  rw [ae_all_iff]
  intro j
  have hi (n : ℕ) : μ (A (j+n)) = μ (A j) := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ,← add_assoc,hp,ih]
  let F (n : ℕ) := (A (j+n)).indicator (1 : Ω → ℝ≥0∞)
  have hl : ∀ᵐ ω ∂μ, Tendsto (fun n => F n ω) atTop (𝓝 0) := by
    filter_upwards [hb] with ω hω
    obtain ⟨k,hk⟩ := hω
    apply tendsto_const_nhds.congr'
    filter_upwards [(tendsto_atTop_add_const_left atTop j tendsto_natCast_atTop_atTop)
      (eventually_gt_atTop k)] with n hn
    have hf : ω ∉ A (j+n) := fun h => hn.not_ge (hk h)
    exact (indicator_of_notMem hf _).symm
  have hm (n : ℕ) : Measurable (F n) := measurable_const.indicator (hA _)
  have hbound (n : ℕ) : F n ≤ᵐ[μ] (1 : Ω → ℝ≥0∞) :=
    ae_of_all _ fun _ => indicator_le_self' (fun _ _ => bot_le) _
  have hd := tendsto_lintegral_of_dominated_convergence 1 hm hbound (by simp)
    (f := fun _ => 0) hl
  simp only [F,lintegral_indicator_one (hA _),hi,lintegral_zero] at hd
  have hz : μ (A j) = 0 := tendsto_nhds_unique tendsto_const_nhds hd
  simpa only [ae_iff,not_not,ofPred_mem_eq] using hz

variable [MeasurableEq Z] {ν : Measure (Ω × Z)} [IsProbabilityMeasure ν]
    {φ : Ω → Z → Z} {D : Ω → ℤ → Z} {A : ℤ → Set Ω}

omit [IsFiniteMeasure μ] in
theorem stationary_flag_avoids
    (hp : MeasurePreserving Prod.fst ν μ) (hν : MeasurePreserving (skewStep T φ) ν ν)
    (hφ : ∀ᵐ ω ∂μ, Function.Injective (φ ω))
    (hA : ∀ j, MeasurableSet (A j)) (hD : ∀ j, Measurable (fun ω => D ω j))
    (he : ∀ j, ∀ᵐ ω ∂μ, (T ω ∈ A j ↔ ω ∈ A (j+1)) ∧
      (ω ∈ A (j+1) → D (T ω) j = φ ω (D ω (j+1))))
    (hf : ∀ᵐ ω ∂μ, ∀ z, {j | ω ∈ A j ∧ D ω j = z}.Finite) :
    ∀ᵐ p ∂ν, ∀ j, p.1 ∈ A j → D p.1 j ≠ p.2 := by
  let H (j : ℤ) := {p : Ω × Z | p.1 ∈ A j ∧ D p.1 j = p.2}
  have hm (j : ℤ) : MeasurableSet (H j) :=
    ((hA j).preimage measurable_fst).inter
      (measurableSet_eq_fun ((hD j).comp measurable_fst) measurable_snd)
  have hs (j : ℤ) : ∀ᵐ p ∂ν, skewStep T φ p ∈ H j ↔ p ∈ H (j+1) := by
    filter_upwards [hp.quasiMeasurePreserving.ae (he j),
      hp.quasiMeasurePreserving.ae hφ] with p h₁ h₂
    simp only [H,skewStep,mem_ofPred_eq,h₁.1]
    exact and_congr_right fun ha => by rw [h₁.2 ha,h₂.eq_iff]
  have hb : ∀ᵐ p ∂ν, BddAbove {j | p ∈ H j} :=
    (hp.quasiMeasurePreserving.ae hf).mono fun p hp' => (hp' p.2).bddAbove
  filter_upwards [stationary_hits_empty hν hm hs hb] with p h
  exact fun j hj hz => h j ⟨hj,hz⟩

end Directions.BandGap.Lift
