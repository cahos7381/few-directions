module

public import Lift30.Flows.LawShift
public import Lift30.Flows.RowProduct

/-! # Limits of square orbit samples with a varying state are stationary -/

@[expose] public section
noncomputable section
open Filter Finset Topology MeasureTheory
open Directions.BandGap.Lift Directions.BandGap.Lift.Average
namespace Lift30.Square

theorem axis_telescopes (g : ℤ → ℝ) (n : ℕ) :
    (∑ i ∈ Tail.axis n, (g (i+1)-g i)) = g (n+1)-g (-(n:ℤ)) := by
  change (∑ i ∈ Row.axis n, (g (i+1)-g i)) = _
  rw [Row.sum_axis]
  have ha := sum_range_sub (fun i => g (i:ℤ)) n
  have hb := sum_range_sub' (fun i => g (-(i:ℤ))) n
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,neg_zero,neg_add,← sub_eq_add_neg] at ha hb
  simp only [sub_add_cancel,ha,hb]
  ring

variable {X : Type*}

theorem avg_step (U : Axis X) {g : X → ℝ} {C : ℝ} (h : ∀ x, |g x| ≤ C)
    (n : ℕ) (x : X) :
    |U.avg (g ∘ U.pos) n x - U.avg g n x| ≤ 2*C/(2*n+1:ℝ) := by
  have hu (i : ℤ) : U.pos (U.move i x) = U.move (i+1) x := by
    rw [Axis.pos,← U.add,add_comm]
  rw [Axis.avg,Axis.avg,← mul_sub,← sum_sub_distrib]
  simp only [Function.comp_apply,hu]
  rw [axis_telescopes (fun i => g (U.move i x)),abs_mul,abs_of_nonneg (by positivity :
    (0:ℝ) ≤ (2*n+1:ℝ)⁻¹),div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (abs_sub _ _).trans ((add_le_add (h _) (h _)).trans_eq (two_mul _).symm)

variable {U V : Axis X} {g : X → ℝ} {C : ℝ}

theorem avg_first (hcomm : U.Commutes V) (h : ∀ x, |g x| ≤ C) (n : ℕ) (x : X) :
    |U.avg (V.avg (g ∘ U.pos) n) n x - U.avg (V.avg g n) n x| ≤ 2*C/(2*n+1:ℝ) := by
  have he : V.avg (g ∘ U.pos) n = V.avg g n ∘ U.pos := by
    funext y
    simp only [Axis.avg, Function.comp_apply,Axis.pos,fun k => hcomm 1 k y]
  rw [he]
  exact avg_step U (V.avg_bound h n) n x

theorem avg_second (U V : Axis X) (h : ∀ x, |g x| ≤ C) (n : ℕ) (x : X) :
    |U.avg (V.avg (g ∘ V.pos) n) n x - U.avg (V.avg g n) n x| ≤ 2*C/(2*n+1:ℝ) := by
  apply (U.avg_abs_sub_le _ _ _ _).trans
  exact (U.avg_mono (fun y => avg_step V h n y) n x).trans_eq (U.avg_const _ n x)

variable [MeasurableSpace X] {μ : Measure X}

theorem preserves (h : MeasurePreserving U.pos μ μ) (hm : Measurable U.neg) :
    U.Preserves μ := by
  have hneg : MeasurePreserving U.neg μ μ := by
    refine ⟨hm,?_⟩
    have he := Measure.map_map hm h.measurable (μ:=μ)
    rw [h.map_eq,show U.neg ∘ U.pos = id from funext U.inverse,Measure.map_id] at he
    exact he
  intro k
  rcases le_total 0 k with hk|hk
  · have h' : U.move (k.toNat:ℤ) = U.pos^[k.toNat] := funext (U.nat_move _)
    rw [Int.toNat_of_nonneg hk] at h'
    rw [h']
    exact h.iterate _
  · have h' : U.move (-((-k).toNat:ℤ)) = U.neg^[(-k).toNat] := funext (U.neg_move _)
    rw [Int.toNat_of_nonneg (neg_nonneg.mpr hk),neg_neg] at h'
    rw [h']
    exact hneg.iterate _

variable [MetricSpace X] [CompactSpace X] [BorelSpace X]
  {N : ℕ → ℕ} {x : ℕ → X} {π : ProbabilityMeasure X}

def Limit (U V : Axis X) (N : ℕ → ℕ) (x : ℕ → X) (π : ProbabilityMeasure X) : Prop :=
  Tendsto (fun n => squareSample U V id (x n) (N n)) atTop (𝓝 π)

theorem Limit.average (h : Limit U V N x π) (f : C(X,ℝ)) :
    Tendsto (fun n => U.avg (V.avg f (N n)) (N n) (x n)) atTop
      (𝓝 (∫ y, f y ∂(π:Measure X))) := by
  unfold Limit at h
  simpa only [integral_squareSample,Function.comp_id] using
    ProbabilityMeasure.tendsto_integral_of_compactSpace f h

theorem Limit.axis (h : Limit U V N x π) (hN : Tendsto N atTop atTop)
    (A : Axis X) (ha : ∀ i, Continuous (A.move i))
    (hstep : ∀ f : C(X,ℝ), ∀ n, ∀ y : X,
      |U.avg (V.avg (f ∘ A.pos) n) n y - U.avg (V.avg f n) n y| ≤ 2*‖f‖/(2*n+1:ℝ)) :
    A.Preserves (π:Measure X) := by
  apply preserves _ (ha _).measurable
  refine ⟨(ha _).measurable,?_⟩
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro g
  rw [integral_map_of_stronglyMeasurable (ha _).measurable g.continuous.stronglyMeasurable]
  let f := g.toContinuousMap
  let b := f.comp (⟨A.pos,ha _⟩:C(X,X))
  have ht := (h.average b).sub (h.average f)
  have hden : Tendsto (fun n => 2*(N n:ℝ)+1) atTop atTop := by
    exact tendsto_atTop_mono (f:=fun n => (N n:ℝ))
      (fun n => by have := Nat.cast_nonneg (α:=ℝ) (N n);linarith)
      (tendsto_natCast_atTop_atTop.comp hN)
  have hzero : Tendsto (fun n =>
      U.avg (V.avg b (N n)) (N n) (x n)-U.avg (V.avg f (N n)) (N n) (x n))
      atTop (𝓝 0) := by
    apply squeeze_zero_norm _ (hden.const_div_atTop (2*‖f‖))
    intro n
    rw [Real.norm_eq_abs]
    exact hstep f _ _
  exact sub_eq_zero.mp (tendsto_nhds_unique ht hzero)

theorem Limit.stationary (h : Limit U V N x π) (hN : Tendsto N atTop atTop)
    (hcomm : U.Commutes V) (hu : ∀ i, Continuous (U.move i))
    (hv : ∀ i, Continuous (V.move i)) :
    U.Preserves (π:Measure X) ∧ V.Preserves (π:Measure X) :=
  ⟨h.axis hN U hu (fun f => avg_first hcomm (test_bound f)),
   h.axis hN V hv (fun f => avg_second U V (test_bound f))⟩

theorem subsequence (U V : Axis X) (N : ℕ → ℕ) (x : ℕ → X) :
    ∃ π : ProbabilityMeasure X, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Limit U V (N ∘ φ) (x ∘ φ) π := by
  let : FirstCountableTopology (ProbabilityMeasure X) :=
    (moments_embedding (K:=X)).isEmbedding.firstCountableTopology
  exact CompactSpace.tendsto_subseq (fun n => squareSample U V id (x n) (N n))

end Lift30.Square
