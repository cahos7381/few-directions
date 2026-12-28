module

public import Directions.Rigidity.Mantle27Filter

/-!
# A full real-slope cut from determinant tests on continuity masks
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle

variable {ι : Type*} {l : Filter ι} [l.NeBot] {P A : ι → Finset ℂ}
  {μ : Measure ℂ} [IsFiniteMeasure μ] {C α B M : ℝ}
  {σ : Measure ℝ} [IsFiniteMeasure σ] {K H R a : ℝ} {U V : Set ℝ}

def ContinuousPencils (μ : Measure ℂ) (σ : Measure ℝ) (H R : ℝ) (U : Set ℝ) (a : ℝ) : Prop :=
  ∀ (q : ℚ), (q : ℝ) ∈ Ioo (0:ℝ) 1 →
    ∀ S T D : Set ℂ, ContinuityMask μ S → ContinuityMask μ T → ContinuityMask μ D →
      Disjoint S T → S ∪ T ⊆ D → MaskPencil μ σ S T D q H R U a

omit [IsFiniteMeasure σ] in
theorem ContinuousPencils.dense (h : ContinuousPencils μ σ H R U a) :
    DensePencils μ σ H R U a := by
  obtain ⟨𝒜,ha,hd,hall⟩ := exists_continuity_dense μ
  refine ⟨𝒜,ha,hd,?_⟩
  intro q hq X hX Y hY Z hZ
  have hx := hall X hX
  have hy := hall Y hY
  have hz := hall Z hZ
  exact h q hq _ _ _ (hx.diff hz) ((hy.diff hx).diff hz) hz.compl
    (disjoint_left.mpr (fun _ hu hv => hv.1.2 hu.1)) (union_subset
      (fun _ hu => hu.2) (fun _ hu => hu.2))

theorem chart_window (hp : 0 < B) (hn : 0 ≤ K) (he : B*(K+1)+B < H) (hr : H < R) :
    ChartDomain B (K+1) H R 1 (Ioo (-K) K) (Icc (-(K+1)) (K+1)) := by
  refine ⟨lt_trans (by positivity) he,hr,he,fun _ hx => abs_le.mpr hx,
    isOpen_Ioo,isCompact_Icc,zero_lt_one,?_⟩
  intro s hs x hx
  rw [Metric.mem_closedBall,Real.dist_eq,abs_le] at hx
  exact ⟨by linarith only [hs.1,hx.1],by linarith only [hs.2,hx.2]⟩

omit [IsFiniteMeasure μ] [IsFiniteMeasure σ] in
theorem OrdinaryCuts.univ (h : ∀ n : ℕ, OrdinaryCuts μ σ (Ioo (-(n:ℝ)) n)) :
    OrdinaryCuts μ σ Set.univ := by
  filter_upwards [ae_all_iff.mpr h] with s hs _
  obtain ⟨n,hn⟩ := exists_nat_gt |s|
  exact hs n (abs_lt.mp hn)

theorem cloud_ordinary_global (h : Frost.Cloud l P P μ C α B) (hp : 0 < B)
    (hv : ∀ᵐ p ∂μ, seen μ univ p ≤ σ)
    (ht : ∀ K : ℝ, 0 < K → ∃ H R : ℝ, B*K+B < H ∧ H < R ∧
      ContinuousPencils μ σ H R (Ioo (-(K-1)) (K-1)) 1) :
    OrdinaryCuts μ σ univ := by
  apply OrdinaryCuts.univ
  intro n
  obtain ⟨H,R,he,hr,ht⟩ := ht (n+1) (by positivity)
  rw [add_sub_cancel_right] at ht
  exact cloud_ordinary_cuts h hp hv (chart_window hp (Nat.cast_nonneg _) he hr) ht.dense

end Directions.Mantle
