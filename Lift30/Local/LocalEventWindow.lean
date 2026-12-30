/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Local.LocalTwin

/-!
# Simultaneously small occupation fractions for countably many events
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
namespace Directions.BandGap.Lift

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

theorem tail_real_zero {f : Ω → ℝ} (hf : Measurable f) :
    Tendsto (fun n : ℕ => μ.real {ω | (n:ℝ) < f ω}) atTop (𝓝 0) := by
  let A (n : ℕ) := {ω | (n:ℝ) < f ω}
  have ha (n : ℕ) : MeasurableSet (A n) := measurableSet_lt measurable_const hf
  have hm : Antitone A := by
    intro n m h ω hw
    exact lt_of_le_of_lt (show (n:ℝ) ≤ m by exact_mod_cast h) (show (m:ℝ) < f ω from hw)
  have he : (⋂ n, A n) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro ω hω
    obtain ⟨n,hn⟩ := exists_nat_gt (f ω)
    exact hn.not_ge (le_of_lt (mem_iInter.mp hω n))
  have ht := tendsto_measure_iInter_atTop (μ := μ) (fun n => (ha n).nullMeasurableSet)
    hm ⟨0,measure_ne_top _ _⟩
  rw [he,measure_empty] at ht
  exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht

def eventWindow (A : ℤ → Set Ω) (R n : ℕ) (ω : Ω) : ℝ :=
  axisMean R n (fun j => (A j).indicator (1 : Ω → ℝ) ω)

variable {A : ℤ → Set Ω}

omit [IsFiniteMeasure μ] in
theorem eventWindow_measurable (hA : ∀ j, MeasurableSet (A j)) (R n : ℕ) :
    Measurable (eventWindow A R n) :=
  (Finset.measurable_sum (intWindow R n) (f := fun i => (A i).indicator (1 : Ω → ℝ))
    (fun i _ => measurable_const.indicator (hA i))).div_const (n:ℝ)

omit [MeasurableSpace Ω] [IsFiniteMeasure μ] in
theorem eventWindow_nonneg (A : ℤ → Set Ω) (R n : ℕ) (ω : Ω) :
    0 ≤ eventWindow A R n ω := axisMean_nonneg
      (fun _ => indicator_nonneg (fun _ _ => zero_le_one) ω) _ _

theorem eventWindow_mean (hA : ∀ j, MeasurableSet (A j)) (R n : ℕ) :
    (∫⁻ ω, ENNReal.ofReal (eventWindow A R n ω) ∂μ) =
      ENNReal.ofReal (axisMean R n (fun j => μ.real (A j))) := by
  have hi (i : ℤ) : Integrable ((A i).indicator (1 : Ω → ℝ)) μ :=
    (integrable_const 1).indicator (hA i)
  have he : Integrable (eventWindow A R n) μ :=
    (integrable_finsetSum _ (fun i _ => hi i)).div_const n
  rw [← ofReal_integral_eq_lintegral_ofReal he (ae_of_all _ (eventWindow_nonneg A R n))]
  unfold eventWindow axisMean
  rw [integral_div,integral_finsetSum _ (f := fun i => (A i).indicator (1 : Ω → ℝ))
    (fun i _ => hi i)]
  simp only [integral_indicator_one (hA _)]

theorem eventWindow_subsequence {A : ℕ → ℤ → Set Ω}
    (hA : ∀ q j, MeasurableSet (A q j))
    (hm : ∀ q, Tendsto (fun n => axisMean 1 n (fun j => μ.real (A q j))) atTop (𝓝 0)) :
    ∃ N : ℕ → ℕ, StrictMono N ∧ (∀ n, 0 < N n) ∧
      ∀ᵐ ω ∂μ, ∀ q R, Tendsto (fun n => eventWindow (A q) R (N n) ω) atTop (𝓝 0) := by
  have hh (q R : ℕ) : Tendsto
      (fun n => ∫⁻ ω, ENNReal.ofReal (eventWindow (A q) R n ω) ∂μ) atTop (𝓝 0) := by
    simp only [eventWindow_mean (hA q)]
    have he := ENNReal.tendsto_ofReal (axisMean_zero_enlarge
      (fun _ => measureReal_nonneg) (hm q) R)
    rwa [ENNReal.ofReal_zero] at he
  obtain ⟨N,hN,hn,he⟩ := countable_error_subsequence
    (f := fun r => eventWindow (A (Nat.unpair r).1) (Nat.unpair r).2)
    (fun _ n => eventWindow_measurable (hA _) _ n)
    (fun _ => eventWindow_nonneg _ _) (fun _ => hh _ _)
  refine ⟨N,hN,hn,?_⟩
  filter_upwards [he] with ω hω q R
  simpa only [Nat.unpair_pair] using hω (Nat.pair q R)

end Directions.BandGap.Lift
