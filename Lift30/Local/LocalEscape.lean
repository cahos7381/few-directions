/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Local.LocalEventWindow
public import Lift30.Local.LocalMoving

/-!
# From escape in probability to relative step control on almost every sample

After recentering at j the old time zero is read at -j. The unknown
multiplicative factor cancels when the step is compared to this distance.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
namespace Directions.BandGap.Lift

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedField E]
    {μ : Measure Ω} {S : Ω → ℤ → E}

def ClockEscape (N : ℕ → ℕ) (S : ℤ → E) : Prop :=
  ∀ (R q : ℕ), Tendsto (fun n => axisMean R (N n)
    (fun i => if ‖S i‖ ≤ (q:ℝ) then 1 else 0)) atTop (𝓝 0)

def ClockMeanEscape (μ : Measure Ω) (S : Ω → ℤ → E) : Prop :=
  ∀ q : ℝ, Tendsto (fun n => axisMean 1 n
    (fun i => μ.real {ω | ‖S ω i‖ ≤ q})) atTop (𝓝 0)

def RecenteredClock (μ : Measure Ω) (S : Ω → ℤ → E) : Prop :=
  ∀ j : ℤ, ∃ T : Ω → Ω, MeasurePreserving T μ μ ∧
    ∀ᵐ ω ∂μ, ∃ a : E, a ≠ 0 ∧ ∀ i, S ω (j+i)-S ω j = a * S (T ω) i

theorem ClockEscape.comp {N s : ℕ → ℕ} {S : ℤ → E} (h : ClockEscape N S)
    (hs : Tendsto s atTop atTop) : ClockEscape (N ∘ s) S :=
  fun R q => (h R q).comp hs

def jumpEvent (S : Ω → ℤ → E) (δ : ℝ) (i : ℤ) :=
  {ω | δ*‖S ω i‖ < stepSize (S ω) i}

variable [IsFiniteMeasure μ] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

omit [SecondCountableTopology E] in
theorem RecenteredClock.bound (h : RecenteredClock μ S) (h₀ : ∀ᵐ ω ∂μ, S ω 0 = 0)
    (hm : ∀ j, Measurable (fun ω => S ω j)) {δ : ℝ} (hδ : 0 < δ) (b : ℝ) (j : ℤ) :
    μ.real (jumpEvent S δ j) ≤ μ.real {ω | b < ‖S ω 1‖} +
      μ.real {ω | ‖S ω (-j)‖ ≤ b/δ} := by
  obtain ⟨T,hT,he⟩ := h j
  let A := {ω | b < ‖S ω 1‖}
  let B := {ω | ‖S ω (-j)‖ ≤ b/δ}
  have hm' : MeasurableSet (A ∪ B) :=
    (measurableSet_lt measurable_const (hm 1).norm).union
      (measurableSet_le (hm (-j)).norm measurable_const)
  apply le_trans _ (measureReal_union_le (μ := μ) A B)
  rw [← hT.measureReal_preimage hm'.nullMeasurableSet]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [he,h₀] with ω hω hz
  obtain ⟨a,ha,hh⟩ := hω
  intro hw
  change δ*‖S ω j‖ < dist (S ω (j+1)) (S ω j) at hw
  have hn := congrArg norm (hh (-j))
  rw [add_neg_cancel,hz,zero_sub,norm_neg,norm_mul] at hn
  rw [dist_eq_norm,hh,norm_mul,hn,mul_left_comm] at hw
  have hr := lt_of_mul_lt_mul_left hw (norm_nonneg a)
  change b < ‖S (T ω) 1‖ ∨ ‖S (T ω) (-j)‖ ≤ b/δ
  exact or_iff_not_imp_left.mpr fun h' =>
    (le_div_iff₀ hδ).mpr (by rw [mul_comm]; exact hr.le.trans (le_of_not_gt h'))

omit [SecondCountableTopology E] in
theorem ClockMeanEscape.relative_mean (h : ClockMeanEscape μ S) (ht : RecenteredClock μ S)
    (h₀ : ∀ᵐ ω ∂μ, S ω 0 = 0) (hm : ∀ j, Measurable (fun ω => S ω j))
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n => axisMean 1 n (fun i => μ.real (jumpEvent S δ i))) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨b,hb⟩ := ((tail_real_zero (μ := μ) (hm 1).norm).eventually_lt_const
    (show 0 < ε/6 from by positivity)).exists
  filter_upwards [eventually_gt_atTop 0,(h (b/δ)).eventually_lt_const (half_pos hε)]
    with n hn hh
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (axisMean_nonneg (fun _ => measureReal_nonneg) _ _)]
  have he := axisMean_affine (B := 1) (h := fun i => μ.real {ω | ‖S ω (-i)‖ ≤ (b:ℝ)/δ})
    1 hn (A := μ.real {ω | (b:ℝ) < ‖S ω 1‖}) measureReal_nonneg
    (f := fun i => μ.real (jumpEvent S δ i)) (fun i => by rw [one_mul]; exact ht.bound h₀ hm hδ b i)
  rw [axisMean_neg (fun i => μ.real {ω | ‖S ω i‖ ≤ (b:ℝ)/δ})] at he
  push_cast at he
  exact he.trans_lt (by linarith only [hb,hh])

theorem ClockMeanEscape.sample (h : ClockMeanEscape μ S) (ht : RecenteredClock μ S)
    (h₀ : ∀ᵐ ω ∂μ, S ω 0 = 0) (hm : ∀ j, Measurable (fun ω => S ω j)) :
    ∃ N : ℕ → ℕ, StrictMono N ∧ (∀ n, 0 < N n) ∧
      ∀ᵐ ω ∂μ, ClockEscape N (S ω) ∧ RelativeClock atTop N (S ω) := by
  let δ (q : ℕ) := 1/((q:ℝ)+1)
  let A (q : ℕ) (i : ℤ) := {ω | ‖S ω i‖ ≤ (q:ℝ)} ∪ jumpEvent S (δ q) i
  have ha (q : ℕ) (i : ℤ) : MeasurableSet (A q i) :=
    (measurableSet_le (hm i).norm measurable_const).union
      (measurableSet_lt ((hm i).norm.const_mul _) ((hm (i+1)).dist (hm i)))
  have he (q : ℕ) : Tendsto (fun n => axisMean 1 n (fun i => μ.real (A q i))) atTop (𝓝 0) := by
    have hh := (h q).add (h.relative_mean ht h₀ hm (show 0 < δ q by unfold δ; positivity))
    rw [add_zero] at hh
    refine squeeze_zero (fun _ => axisMean_nonneg (fun _ => measureReal_nonneg) _ _)
      (fun n => ?_) hh
    simp only [axisMean,← add_div,← Finset.sum_add_distrib]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun _ _ => measureReal_union_le _ _))
      (Nat.cast_nonneg _)
  obtain ⟨N,hN,hn,hs⟩ := eventWindow_subsequence ha he
  refine ⟨N,hN,hn,?_⟩
  filter_upwards [hs] with ω hω
  constructor
  · intro R q
    refine squeeze_zero (fun _ => axisMean_nonneg (fun _ => by split <;> norm_num) _ _)
      (fun _ => axisMean_mono (fun i => ?_) _ _) (hω q R)
    split
    · next h' => rw [indicator_of_mem (show ω ∈ A q i from Or.inl h')]; exact le_rfl
    exact indicator_nonneg (fun _ _ => zero_le_one) ω
  intro R ε hε
  obtain ⟨q,hq⟩ := exists_nat_one_div_lt hε
  have hn' (i : ℤ) : 0 ≤ relativeBad (S ω) ε i := by unfold relativeBad; split <;> norm_num
  refine squeeze_zero (fun _ => axisMean_nonneg hn' _ _)
    (fun _ => axisMean_mono (fun i => ?_) _ _) (hω q R)
  unfold relativeBad
  split
  · exact indicator_nonneg (fun _ _ => zero_le_one) ω
  next h' =>
    have hbad : ω ∈ jumpEvent S (δ q) i :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right hq.le (norm_nonneg _)) (lt_of_not_ge h')
    rw [indicator_of_mem (show ω ∈ A q i from Or.inr hbad)]
    exact le_rfl

end Directions.BandGap.Lift
