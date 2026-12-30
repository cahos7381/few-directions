module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Equally spaced rows and the limiting product integral -/

@[expose] public section
noncomputable section
namespace Lift30.Row

open Filter Topology Finset MeasureTheory

variable {K : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

def sectionAverage (ν : Measure K) (f : C(ℝ × K,ℝ)) (x : ℝ) : ℝ :=
  ∫ y, f (x,y) ∂ν

theorem section_cont (ν : Measure K) [IsFiniteMeasure ν] (f : C(ℝ × K,ℝ)) :
    Continuous (sectionAverage ν f) := by
  have hc : Continuous (Function.uncurry (fun x y => f (x,y))) := f.continuous
  unfold sectionAverage
  simpa only [setIntegral_univ] using
    continuous_parametric_integral_of_continuous (μ:=ν) hc isCompact_univ

theorem product_integral (ν : Measure K) [IsFiniteMeasure ν] (f : C(ℝ × K,ℝ))
    {a b : ℝ} (hab : a ≤ b) :
    (∫ z, f z ∂((volume.restrict (Set.Icc a b)).prod ν)) =
      ∫ x in a..b, sectionAverage ν f x := by
  have hi : Integrable f ((volume.restrict (Set.Icc a b)).prod ν) := by
    rw [Measure.restrict_prod_eq_prod_univ]
    exact ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_univ)
      f.continuous.continuousOn
  rw [integral_prod _ hi,intervalIntegral.integral_of_le hab,integral_Icc_eq_integral_Ioc]
  rfl

def mesh (N k : ℕ) : ℝ := k/(N:ℝ)

theorem mesh_mono {N : ℕ} (_hN : 0 < N) : Monotone (mesh N) := by
  intro i j hij
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) (Nat.cast_nonneg _)

theorem mesh_step (N k : ℕ) : mesh N (k+1)-mesh N k = 1/(N:ℝ) := by
  unfold mesh
  rw [Nat.cast_add,Nat.cast_one,← sub_div,add_sub_cancel_left]

theorem mesh_end {N : ℕ} (hN : 0 < N) (A : ℕ) : mesh N (A*N) = A := by
  rw [mesh,Nat.cast_mul,mul_div_cancel_right₀ _ (by positivity : (N:ℝ) ≠ 0)]

theorem mesh_mem {N A k : ℕ} (hN : 0 < N) (hk : k ≤ A*N) :
    mesh N k ∈ Set.Icc (0:ℝ) A :=
  ⟨by unfold mesh; positivity,(mesh_mono hN hk).trans_eq (mesh_end hN A)⟩

theorem grid_error (g : ℝ → ℝ) (hg : Continuous g) (A : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, |(∑ k ∈ range (A*N), g (mesh N k))/(N:ℝ) -
      ∫ x in (0:ℝ)..(A:ℝ), g x| ≤ A*ε := by
  obtain ⟨δ,hδ,hmod⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous
      (hg.continuousOn (s:=Set.Icc (0:ℝ) A))) ε hε
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).eventually_lt_const hδ] with N hN hstep
  let r := fun k => ∫ x in mesh N k..mesh N (k+1), g x
  have hr : ∀ k ∈ range (A*N), |g (mesh N k)/(N:ℝ)-r k| ≤ ε/N := by
    intro k hk
    have hkm := mesh_mono hN (Nat.le_succ k)
    have hleft := mesh_mem hN (mem_range.mp hk).le
    have hright := mesh_mem hN (show k+1 ≤ A*N from mem_range.mp hk)
    have hd : ∀ x ∈ Set.uIoc (mesh N k) (mesh N (k+1)), ‖g (mesh N k)-g x‖ ≤ ε := by
      intro x hx
      rw [Set.uIoc_of_le hkm] at hx
      have hdist : dist (mesh N k) x < δ := by
        rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hx.1.le)]
        linarith only [hx.2,mesh_step N k,hstep]
      rw [← dist_eq_norm]
      exact (hmod _ hleft x ⟨hleft.1.trans hx.1.le,hx.2.trans hright.2⟩ hdist).le
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const hd
    rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      (hg.intervalIntegrable _ _),intervalIntegral.integral_const,smul_eq_mul,
      Real.norm_eq_abs,mesh_step,abs_of_pos (by positivity : (0:ℝ) < 1/N)] at hb
    simpa only [r,div_eq_mul_inv,mul_comm,mul_one,one_mul] using hb
  have hsum : (∑ k ∈ range (A*N), r k) = ∫ x in (0:ℝ)..(A:ℝ), g x := by
    have he := intervalIntegral.sum_integral_adjacent_intervals (f:=g) (μ:=volume)
      (n:=A*N) (a:=mesh N) (fun _ _ => hg.intervalIntegrable _ _)
    rwa [mesh_end hN,show mesh N 0 = 0 by simp [mesh]] at he
  rw [← hsum,div_eq_mul_inv,sum_mul,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  have hh := sum_le_card_nsmul (range (A*N)) (fun k => |g (mesh N k)/(N:ℝ)-r k|)
    (ε/N) hr
  rw [card_range,nsmul_eq_mul,Nat.cast_mul] at hh
  simp only [← div_eq_mul_inv]
  apply hh.trans
  exact le_of_eq (by field_simp)

theorem grid_tendsto (g : ℝ → ℝ) (hg : Continuous g) (A : ℕ) :
    Tendsto (fun N : ℕ => (∑ k ∈ range (A*N), g (mesh N k))/(N:ℝ))
      atTop (𝓝 (∫ x in (0:ℝ)..(A:ℝ), g x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hp : 0 < ε/((A:ℝ)+1) := by positivity
  filter_upwards [grid_error g hg A hp] with N hn
  rw [Real.dist_eq]
  apply hn.trans_lt
  rw [← mul_div_assoc]
  apply (div_lt_iff₀ (by positivity)).mpr
  linarith

end Lift30.Row
