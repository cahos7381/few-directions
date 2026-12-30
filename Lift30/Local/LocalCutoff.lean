module

public import Lift30.Local.LocalWeakCompare

/-!
# Compact cutoffs inside an open set of full measure

The scalar gate will be the product of the distances of the real and
conjugate horizontal coordinates. This cuts off both diagonals.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
namespace Directions.BandGap.Lift

variable {X : Type*} [MetricSpace X] {f : X → ℝ}

def clip (f : X → ℝ) (o : X) (n : ℕ) (x : X) : ℝ≥0 :=
  (min ((n:ℝ)-dist x o) (n*f x-1)).toNNReal

theorem clip_continuous (hf : Continuous f) (o : X) (n : ℕ) : Continuous (clip f o n) :=
  continuous_real_toNNReal.comp
    ((continuous_const.sub (continuous_id.dist continuous_const)).min
      ((continuous_const.mul hf).sub continuous_const))

theorem clip_ne_iff (f : X → ℝ) (o : X) (n : ℕ) (x : X) :
    clip f o n x ≠ 0 ↔ dist x o < n ∧ 1 < n*f x := by
  rw [← pos_iff_ne_zero,clip,Real.toNNReal_pos,lt_min_iff,sub_pos,sub_pos]

theorem clip_compact [ProperSpace X] (f : X → ℝ) (o : X) (n : ℕ) :
    HasCompactSupport (clip f o n) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall o n)
  exact fun x hx => Metric.mem_closedBall.mpr ((clip_ne_iff f o n x).mp hx).1.le

theorem clip_positive (hf : Continuous f) (o : X) (n : ℕ) :
    tsupport (clip f o n) ⊆ {x | 0 < f x} := by
  have hs : Function.support (clip f o n) ⊆ {x | 1 ≤ n*f x} :=
    fun x hx => ((clip_ne_iff f o n x).mp hx).2.le
  have ht := closure_minimal hs (isClosed_le continuous_const (continuous_const.mul hf))
  intro x hx
  have hh : 1 ≤ n*f x := ht hx
  exact pos_of_mul_pos_right (zero_lt_one.trans_le hh) (Nat.cast_nonneg _)

theorem clip_cover (o : X) {x : X} (hx : 0 < f x) :
    ∃ n : ℕ, (clip f o n x : ENNReal) ≠ 0 := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max (dist x o) (1/f x))
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hn
  exact ⟨n,ENNReal.coe_ne_zero.mpr ((clip_ne_iff f o n x).mpr
    ⟨h₁,(div_lt_iff₀ hx).mp h₂⟩)⟩

theorem clip_finite [ProperSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {ν : Measure X} [IsFiniteMeasureOnCompacts ν] (hf : Continuous f) (o : X) (n : ℕ) :
    (∫⁻ x, (clip f o n x : ENNReal) ∂ν) < ⊤ := by
  have hc : Continuous (fun x => (clip f o n x : ℝ)) :=
    NNReal.continuous_coe.comp (clip_continuous hf o n)
  have hs := (clip_compact f o n).comp_left (g := fun x : ℝ≥0 => (x : ℝ)) rfl
  simp_rw [ENNReal.coe_nnreal_eq]
  exact (hc.integrable_of_hasCompactSupport hs).lintegral_lt_top

variable {Z : Type*} [TopologicalSpace Z]

theorem clip_product_tsupport {g : X × Z → ℝ≥0} (o : X) (n : ℕ) :
    tsupport (fun p : X × Z => clip f o n p.1*g p) ⊆ tsupport (clip f o n) ×ˢ univ := by
  apply closure_minimal _ ((isClosed_tsupport _).prod isClosed_univ)
  intro p hp
  have hne := (mul_ne_zero_iff.mp (Function.mem_support.mp hp)).1
  exact ⟨subset_tsupport _ hne,mem_univ _⟩

theorem clip_product_compact [ProperSpace X] [CompactSpace Z] {g : X × Z → ℝ≥0}
    (o : X) (n : ℕ) : HasCompactSupport (fun p : X × Z => clip f o n p.1*g p) := by
  have hh : IsCompact (tsupport (clip f o n)) := clip_compact _ _ _
  exact (hh.prod isCompact_univ).of_isClosed_subset (isClosed_tsupport _)
    (clip_product_tsupport o n)

theorem clip_product_positive (hf : Continuous f) {g : X × Z → ℝ≥0}
    (o : X) (n : ℕ) (p : X × Z)
    (hp : p ∈ tsupport (fun p : X × Z => clip f o n p.1*g p)) : 0 < f p.1 :=
  clip_positive hf o n (clip_product_tsupport o n hp).1

end Directions.BandGap.Lift
