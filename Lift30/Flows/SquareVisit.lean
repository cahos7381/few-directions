module

public import Lift30.Flows.SquareVary
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Topology.UrysohnsLemma

/-! # Reading support points and marginals of varying square samples -/

@[expose] public section
noncomputable section
open Filter Finset Topology MeasureTheory
open Directions.BandGap.Lift Directions.BandGap.Lift.Average
open scoped ENNReal
namespace Lift30.Square

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {N : ℕ → ℕ} {x : ℕ → X} {U V : Axis X} {π : ProbabilityMeasure X}

def Realized (U V : Axis X) (N : ℕ → ℕ) (x : ℕ → X) (y : X) : Prop :=
  ∃ (φ : ℕ → ℕ) (t a : ℕ → ℤ), Tendsto φ atTop atTop ∧
    (∀ m, t m ∈ Tail.axis (N (φ m))) ∧ (∀ m, a m ∈ Tail.axis (N (φ m))) ∧
    Tendsto (fun m => V.move (a m) (U.move (t m) (x (φ m)))) atTop (𝓝 y)

theorem Limit.visit (h : Limit U V N x π) {y : X} (hy : y ∈ (π:Measure X).support)
    {A : Set X} (hA : IsOpen A) (ha : y ∈ A) :
    ∀ᶠ n in atTop, ∃ w ∈ Tail.box (N n), atOffset U V (x n) w ∈ A := by
  obtain ⟨f,hzero,hone,hf⟩ := exists_continuous_zero_one_of_isClosed hA.isClosed_compl
    (isClosed_singleton (x:=y)) (by simpa using ha)
  have hp : 0 < ∫ z, f z ∂(π:Measure X) := by
    apply (integral_pos_iff_support_of_nonneg (fun z => (hf z).1)
      (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mpr
    apply (Measure.mem_support_iff_forall y).mp hy
    have he : f y = 1 := hone (Set.mem_singleton _)
    exact f.continuous.continuousAt.eventually_ne (by rw [he];norm_num : f y ≠ 0)
  unfold Limit at h
  filter_upwards [(ProbabilityMeasure.tendsto_integral_of_compactSpace f h).eventually_const_lt hp]
    with n hn
  by_contra! he
  rw [squareSample,integral_sample,sum_eq_zero, mul_zero] at hn
  · exact lt_irrefl _ hn
  · intro w hw
    exact hzero (he w hw)

theorem Limit.realized (h : Limit U V N x π) {y : X} (hy : y ∈ (π:Measure X).support) :
    Realized U V N x y := by
  have hh (m : ℕ) : ∃ n ≥ m, ∃ w ∈ Tail.box (N n),
      dist (atOffset U V (x n) w) y < 1/((m:ℝ)+1) := by
    exact ((eventually_ge_atTop m).and
      (h.visit hy Metric.isOpen_ball (Metric.mem_ball_self (by positivity)))).exists
  choose φ hφ w hw hd using hh
  refine ⟨φ,fun m => (w m).1,fun m => (w m).2,tendsto_atTop_mono hφ tendsto_id,
    fun m => (mem_product.mp (hw m)).1,fun m => (mem_product.mp (hw m)).2,?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  have ht : Tendsto (fun m : ℕ => (m:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (f:=fun m : ℕ => (m:ℝ)) (fun _ => by linarith)
      tendsto_natCast_atTop_atTop
  filter_upwards [(ht.const_div_atTop 1).eventually_lt_const hε] with m hm
  exact (hd m).trans hm

theorem Limit.ae_realized (h : Limit U V N x π) :
    ∀ᵐ y ∂(π:Measure X), Realized U V N x y :=
  (show ∀ᵐ y ∂(π:Measure X), y ∈ (π:Measure X).support from Measure.support_mem_ae).mono
    fun _ hy => h.realized hy

variable {K : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {ν : ProbabilityMeasure K} {Y : Type*}

theorem Limit.projection (h : Limit U V N x π) (p : C(X,K)) {T S : Axis Y}
    {f : Y → K} {ω : Y}
    (he : ∀ n t a, p (V.move a (U.move t (x n))) = f (S.move a (T.move t ω)))
    (hl : Tendsto (fun n => squareSample T S f ω (N n)) atTop (𝓝 ν)) :
    (π:Measure X).map p = (ν:Measure K) := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro g
  rw [integral_map_of_stronglyMeasurable p.continuous.measurable g.continuous.stronglyMeasurable]
  refine tendsto_nhds_unique (h.average (g.toContinuousMap.comp p))
    ((ProbabilityMeasure.tendsto_integral_of_compactSpace g hl).congr' ?_)
  filter_upwards with n
  rw [integral_squareSample]
  simp only [Axis.avg,ContinuousMap.comp_apply,Function.comp_apply,he]
  rfl

theorem sum_uniform (m : ℕ) (g : ℤ → ℝ) :
    (∑ i ∈ range (2*m+1),g ((i:ℤ)-m)) = ∑ i ∈ Tail.axis m, g i := by
  apply sum_bij' (fun (i : ℕ) _ => (i:ℤ)-m) (fun j _ => (j+m).toNat)
  all_goals intros; simp only [Tail.axis,mem_range,mem_Icc] at *
  all_goals omega

theorem Limit.scaled {R : ℕ → ℕ} (h : Limit U V (fun n => 5*R n) x π)
    (hR : Tendsto R atTop atTop) (f : C(X,ℝ)) :
    Tendsto (fun n => (∑ t ∈ Tail.axis (5*R n),∑ i ∈ range (2*(5*R n)+1),
      f (V.move ((i:ℤ)-(5*R n:ℕ)) (U.move t (x n))))/(R n:ℝ)^2)
      atTop (𝓝 (∫ y, f y ∂((100:ℝ≥0∞) • (π:Measure X)))) := by
  have ht := (h.average f)
  have hs := ((tendsto_const_nhds (x:=(10:ℝ))).add
    ((tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).comp hR)).pow 2
  rw [add_zero,show (10:ℝ)^2 = 100 by norm_num] at hs
  rw [integral_smul_measure,smul_eq_mul]
  rw [ENNReal.toReal_ofNat]
  refine (hs.mul ht).congr' ?_
  filter_upwards [hR.eventually (eventually_gt_atTop 0)] with n hn
  dsimp only [Function.comp_apply]
  simp_rw [fun t => sum_uniform (5*R n) (fun a => f (V.move a (U.move t (x n))))]
  simp only [Axis.avg,Nat.cast_mul,Nat.cast_ofNat,← mul_sum]
  field_simp
  ring

end Lift30.Square
