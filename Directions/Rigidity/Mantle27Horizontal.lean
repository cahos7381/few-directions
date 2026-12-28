module

public import Directions.Rigidity.Mantle27Roof

/-!
# The symmetric horizontal displacement has no first-order effect
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle


variable {φ F : ℝ → ℝ} {a t K : ℝ}

/-- The tests are bounded, globally Lipschitz and locally affine almost everywhere. -/
structure FlatTest (φ : ℝ → ℝ) (K : ℝ) : Prop where
  continuous : Continuous φ
  nonneg : ∀ x, 0 ≤ φ x
  bound : ∀ x, ‖φ x‖ ≤ 1
  lip : ∀ x y, |φ x-φ y| ≤ K * |x-y|
  affine : ∀ᵐ x : ℝ, ∀ᶠ a in 𝓝 0, φ (x+a) + φ (x-a) = 2*φ x

theorem ramp_test {r R : ℝ} (h : r < R) (s : ℝ) :
    FlatTest (ramp s r R) (2/(R-r)) :=
  ⟨ramp_continuous _ _ _,ramp_nonneg h s,ramp_norm h s,ramp_lipschitz h s,ramp_affine_ae ..⟩

def secondShift (φ : ℝ → ℝ) (t a x : ℝ) :=
  (φ (x+t*a) + φ (x-t*a) - 2*φ x)/t

def horizontal (F φ : ℝ → ℝ) (t a : ℝ) := ∫ x, F x * secondShift φ t a x

theorem FlatTest.K_nonneg (hf : FlatTest φ K) : 0 ≤ K := by
  simpa using (abs_nonneg _).trans (hf.lip 1 0)

theorem FlatTest.shift_measurable (hf : FlatTest φ K) (t a : ℝ) :
    Measurable (secondShift φ t a) := by
  have hm := hf.continuous.measurable
  unfold secondShift
  fun_prop

theorem FlatTest.shift_le (hf : FlatTest φ K) (ht : 0 < t) (ha : |a| ≤ 1) (x : ℝ) :
    ‖secondShift φ t a x‖ ≤ 2*K := by
  rw [secondShift,Real.norm_eq_abs,abs_div,abs_of_pos ht,div_le_iff₀ ht,
    show φ (x+t*a) + φ (x-t*a) - 2*φ x =
      (φ (x+t*a)-φ x) + (φ (x-t*a)-φ x) by ring]
  apply (abs_add_le _ _).trans
  apply (add_le_add (hf.lip _ _) (hf.lip _ _)).trans
  rw [add_sub_cancel_left,sub_right_comm,sub_self,zero_sub,abs_neg,abs_mul,abs_of_pos ht]
  have := mul_le_of_le_one_right ht.le ha
  linarith only [mul_le_mul_of_nonneg_left this hf.K_nonneg]

theorem FlatTest.shift_zero (hf : FlatTest φ K) (a : ℝ) :
    ∀ᵐ x : ℝ, Tendsto (fun t => secondShift φ t a x) (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun t : ℝ => t*a) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      ((continuous_id.fun_mul continuous_const : Continuous (fun t : ℝ => t*a)).tendsto 0)
      (s := Ioi 0))
  filter_upwards [hf.affine] with x hx
  apply tendsto_const_nhds.congr'
  filter_upwards [ht.eventually hx] with t he
  rw [secondShift,he,sub_self,zero_div]

theorem FlatTest.horizontal_measurable (hf : FlatTest φ K) (hm : Measurable F) (t : ℝ) :
    Measurable (horizontal F φ t) := by
  have hφ := hf.continuous.measurable
  have h : Measurable (Function.uncurry (fun a x => F x * secondShift φ t a x)) := by
    unfold Function.uncurry secondShift
    fun_prop
  exact h.stronglyMeasurable.integral_prod_right.measurable

theorem FlatTest.horizontal_bound (hf : FlatTest φ K) (hi : Integrable F) (ht : 0 < t)
    (ha : |a| ≤ 1) :
    ‖horizontal F φ t a‖ ≤ ∫ x, ‖F x‖ * (2*K) := by
  apply norm_integral_le_of_norm_le (hi.norm.mul_const _)
  refine ae_of_all _ (fun x => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hf.shift_le ht ha x) (norm_nonneg _)

theorem FlatTest.horizontal_zero (hf : FlatTest φ K) (hi : Integrable F) (ha : |a| ≤ 1) :
    Tendsto (fun t => horizontal F φ t a) (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun t => horizontal F φ t a) (𝓝[>] 0) (𝓝 (∫ _x : ℝ, (0:ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖F x‖ * (2*K))
      (Eventually.of_forall fun _ => hi.aestronglyMeasurable.mul
        (hf.shift_measurable _ _).aestronglyMeasurable) ?_ (hi.norm.mul_const _) ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      refine ae_of_all _ (fun x => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hf.shift_le ht ha x) (norm_nonneg _)
    · filter_upwards [hf.shift_zero a] with x hx
      simpa using hx.const_mul (F x)
  simpa using ht

end Directions.Mantle
