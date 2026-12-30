module

public import Lift30.Flows.Normalize

/-! # A polynomial predictor fixed before choosing a spatial window

Interpolate the observed values at one point of each of three separated
time blocks, then average the polynomials over the three blocks. Its
error against any quadratic is controlled by the three mean errors.
-/

@[expose] public section

noncomputable section
namespace Lift30

variable {J : Type*} {S T U : Finset J} {γ x a b c : ℝ}

/-- A labelled arithmetic mean. -/
def labelMean (S : Finset J) (f : J → ℝ) : ℝ := (∑ i ∈ S, f i) / S.card

theorem labelMean_add (S : Finset J) (f g : J → ℝ) :
    labelMean S (fun i => f i + g i) = labelMean S f + labelMean S g := by
  unfold labelMean
  rw [Finset.sum_add_distrib,add_div]

theorem labelMean_mul (S : Finset J) (r : ℝ) (f : J → ℝ) :
    labelMean S (fun i => r*f i) = r*labelMean S f := by
  unfold labelMean
  rw [← Finset.mul_sum,mul_div_assoc]

theorem labelMean_const (hS : S.Nonempty) (r : ℝ) :
    labelMean S (fun _ => r) = r := by
  unfold labelMean
  have hp : 0 < (S.card:ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hS)
  rw [Finset.sum_const,nsmul_eq_mul,mul_div_cancel_left₀ _ hp.ne']

theorem labelMean_error (hS : S.Nonempty) {f g : J → ℝ} (h : ∀ i ∈ S, |f i-x| ≤ g i) :
    |labelMean S f-x| ≤ labelMean S g := by
  have h₀ : labelMean S f-x = labelMean S (fun i => f i-x) := by
    calc
      _ = labelMean S f - labelMean S (fun _ => x) := by rw [labelMean_const hS]
      _ = _ := by unfold labelMean; rw [Finset.sum_sub_distrib,sub_div]
  rw [h₀]
  unfold labelMean
  rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) S.card)]
  exact div_le_div_of_nonneg_right
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum h)) (Nat.cast_nonneg _)

theorem ClockQuadratic.mean {P : J → ℝ → ℝ} (hP : ∀ i, ClockQuadratic (P i))
    (S : Finset J) : ClockQuadratic (fun t => labelMean S (fun i => P i t)) := by
  unfold ClockQuadratic at hP
  choose a b c h using hP
  refine ⟨labelMean S a,labelMean S b,labelMean S c,?_⟩
  intro t
  simp only [labelMean,h,Finset.sum_add_distrib,← Finset.sum_mul]
  ring

private theorem vandermonde_bound (hγ : 0 < γ) (hx : |x| ≤ 1)
    (hb : |b| ≤ 1) (hc : |c| ≤ 1) (hab : γ ≤ |a-b|) (hac : γ ≤ |a-c|) :
    |clockVandermonde x b c| ≤ 4/γ^2 * |clockVandermonde a b c| := by
  have h₁ : |x-b| ≤ 2 := by linarith only [hx,hb,abs_sub x b]
  have h₂ : |x-c| ≤ 2 := by linarith only [hx,hc,abs_sub x c]
  have hu : |x-b| * |x-c| ≤ 4 := by
    have hh := mul_le_mul h₁ h₂ (abs_nonneg _) (by norm_num)
    linarith only [hh]
  have hl : γ^2 ≤ |a-b| * |a-c| := by
    rw [sq]
    exact mul_le_mul hab hac hγ.le (abs_nonneg _)
  unfold clockVandermonde
  simp only [abs_mul]
  rw [← mul_assoc (4/γ^2)]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  have hh := mul_le_mul_of_nonneg_left hl (by positivity : (0:ℝ) ≤ 4/γ^2)
  rw [div_mul_cancel₀ _ (by positivity : γ^2 ≠ 0)] at hh
  exact hu.trans hh

theorem interpolation_error (hγ : 0 < γ) (hx : |x| ≤ 1)
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1)
    (hab : γ ≤ |a-b|) (hac : γ ≤ |a-c|) (hbc : γ ≤ |b-c|)
    {Q : ℝ → ℝ} (hQ : ClockQuadratic Q) (u v w : ℝ) :
    |clockInterpolate a b c u v w x - Q x| ≤
      4/γ^2 * (|u-Q a| + |v-Q b| + |w-Q c|) := by
  have hne : clockVandermonde a b c ≠ 0 :=
    mul_ne_zero (mul_ne_zero (abs_pos.mp (hγ.trans_le hab))
      (abs_pos.mp (hγ.trans_le hac))) (abs_pos.mp (hγ.trans_le hbc))
  have h₁ := vandermonde_bound hγ hx hb hc hab hac
  have h₂ := vandermonde_bound hγ hx ha hc
    (show γ ≤ |b-a| by rwa [abs_sub_comm]) hbc
  have h₃ := vandermonde_bound hγ hx ha hb (show γ ≤ |c-a| by rwa [abs_sub_comm])
    (show γ ≤ |c-b| by rwa [abs_sub_comm])
  have swap : ∀ d, clockVandermonde d a c = -clockVandermonde a d c := by
    intro d
    unfold clockVandermonde
    ring
  have cycle : ∀ d, clockVandermonde d a b = clockVandermonde a b d := by
    intro d
    unfold clockVandermonde
    ring
  rw [swap x,swap b,abs_neg,abs_neg] at h₂
  rw [cycle x,cycle c] at h₃
  rw [clockInterpolate_sub hne hQ,clockInterpolate,abs_div]
  apply (div_le_iff₀ (abs_pos.mpr hne)).mpr
  apply (abs_add_three _ _ _).trans
  rw [abs_mul,abs_mul,abs_mul]
  have hu := mul_le_mul_of_nonneg_right h₁ (abs_nonneg (u-Q a))
  have hv := mul_le_mul_of_nonneg_right h₂ (abs_nonneg (v-Q b))
  have hw := mul_le_mul_of_nonneg_right h₃ (abs_nonneg (w-Q c))
  linarith only [hu,hv,hw]

/-- The average is computed entirely from the finite clock before the
choice of any witnessing spatial window. -/
def predictedQuad (S T U : Finset J) (t d : J → ℝ) (x : ℝ) : ℝ :=
  labelMean S fun i => labelMean T fun j => labelMean U fun k =>
    clockInterpolate (t i) (t j) (t k) (d i) (d j) (d k) x

theorem predictedQuad_quadratic (S T U : Finset J) (t d : J → ℝ) :
    ClockQuadratic (predictedQuad S T U t d) := by
  unfold predictedQuad
  apply ClockQuadratic.mean
  intro i
  apply ClockQuadratic.mean
  intro j
  apply ClockQuadratic.mean
  intro k
  exact clockInterpolate_quadratic _ _ _ _ _ _

theorem predictedQuad_bound {t d : J → ℝ} (hγ : 0 < γ) (hx : |x| ≤ 1)
    (hS : S.Nonempty) (hT : T.Nonempty) (hU : U.Nonempty)
    (hsep : ∀ i ∈ S, ∀ j ∈ T, ∀ k ∈ U,
      |t i| ≤ 1 ∧ |t j| ≤ 1 ∧ |t k| ≤ 1 ∧
      γ ≤ |t i-t j| ∧ γ ≤ |t i-t k| ∧ γ ≤ |t j-t k|)
    {Q : ℝ → ℝ} (hQ : ClockQuadratic Q) :
    |predictedQuad S T U t d x-Q x| ≤ 4/γ^2 *
      (labelMean S (fun i => |d i-Q (t i)|) +
      labelMean T (fun j => |d j-Q (t j)|) +
      labelMean U (fun k => |d k-Q (t k)|)) := by
  let err := fun i => |d i-Q (t i)|
  have h : |predictedQuad S T U t d x-Q x| ≤
      labelMean S (fun i => labelMean T (fun j => labelMean U (fun k =>
      4/γ^2 * (err i + err j + err k)))) := by
    unfold predictedQuad
    apply labelMean_error hS
    intro i hi
    apply labelMean_error hT
    intro j hj
    apply labelMean_error hU
    intro k hk
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hsep i hi j hj k hk
    exact interpolation_error hγ hx h₁ h₂ h₃ h₄ h₅ h₆ hQ _ _ _
  simpa only [labelMean_mul,labelMean_add,labelMean_const hS,labelMean_const hT,
    labelMean_const hU,err] using h

end Lift30
