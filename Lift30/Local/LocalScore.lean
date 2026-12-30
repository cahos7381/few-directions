module

public import Lift30.Flows.SortedGrid
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Affine lifted rows force vanishing local block errors

The local lifted equation is used only at one active matching to identify
the affine slope. The intercept disappears by the centered velocity law.
Truncation may instead set the whole local score row to zero.
-/

@[expose] public section
noncomputable section
namespace Lift30

open Filter Topology Finset MeasureTheory

/-- The row extracted from the marked extension after the affine lift. -/
def CalibratedRow (w : ℕ → ℝ) : Prop :=
  ∃ (v z : ℤ → ℝ) (r c : ℝ),
    (∀ i : ℕ, w i = r*v i*(z i-c*v i)) ∧
    (r = 0 ∨ ∃ i j, v i ≠ v j ∧ z i-z j = c*(v i-v j)) ∧
    (∃ a b : ℝ, ∀ i, z i = a*v i+b) ∧
    Tendsto (fun m => blockMean m (fun i => v i) 0) atTop (𝓝 0)

theorem CalibratedRow.centered {w : ℕ → ℝ} (hw : CalibratedRow w) :
    Tendsto (fun m => |blockMean m w 0|) atTop (𝓝 0) := by
  obtain ⟨v,z,r,c,he,hact,⟨a,b,ha⟩,hv⟩ := hw
  have h₀ : ∀ i, w i = (r*b)*v i := by
    intro i
    rw [he,ha]
    rcases hact with hr | ⟨j,k,hjk,hc⟩
    · rw [hr]; ring
    have h₁ : a = c := by
      rw [ha,ha] at hc
      apply mul_right_cancel₀ (sub_ne_zero.mpr hjk)
      linarith only [hc]
    rw [h₁]; ring
  have hblock : ∀ m, blockMean m w 0 = (r*b)*blockMean m (fun i => v i) 0 := by
    intro m
    unfold blockMean
    simp only [h₀,← mul_sum,mul_div_assoc]
  simpa only [hblock,mul_zero,abs_zero] using (hv.const_mul (r*b)).abs

theorem abs_blockMean_le {w : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ i, |w i| ≤ M) (m : ℕ) : |blockMean m w 0| ≤ M := by
  by_cases hm : m = 0
  · simpa [hm,blockMean] using hM
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
  unfold blockMean
  rw [abs_div,abs_of_pos hp]
  apply (div_le_iff₀ hp).mpr
  apply (abs_sum_le_sum_abs _ _).trans
  have hs := sum_le_card_nsmul (range m) (fun i => |w (0+i)|) M
    (fun i _ => h (0+i))
  rwa [card_range,nsmul_eq_mul,mul_comm (m:ℝ)] at hs

variable {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]

omit [MeasurableSpace Ω] [OpensMeasurableSpace Ω] in
theorem continuous_abs_block {w : Ω → ℕ → ℝ} (hw : ∀ i, Continuous (fun ω => w ω i))
    (m : ℕ) : Continuous (fun ω => |blockMean m (w ω) 0|) := by
  unfold blockMean
  apply Continuous.abs
  apply Continuous.div_const
  exact continuous_finsetSum _ (fun _ _ => hw _)

theorem calibrated_integral {μ : Measure Ω} [IsFiniteMeasure μ] {w : Ω → ℕ → ℝ}
    (hw : ∀ i, Continuous (fun ω => w ω i))
    (hb : ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ ω ∂μ, ∀ i, |w ω i| ≤ M)
    (hrow : ∀ᵐ ω ∂μ, CalibratedRow (w ω)) :
    Tendsto (fun m => ∫ ω, |blockMean m (w ω) 0| ∂μ) atTop (𝓝 0) := by
  obtain ⟨M,hM,hbound⟩ := hb
  rw [← integral_zero Ω ℝ (μ:=μ)]
  apply tendsto_integral_of_dominated_convergence (fun _ => M)
    (fun m => (continuous_abs_block hw m).aestronglyMeasurable) (integrable_const _)
  · intro m
    filter_upwards [hbound] with ω hω
    rw [Real.norm_eq_abs,abs_abs]
    exact abs_blockMean_le hM hω m
  · exact hrow.mono (fun _ h => h.centered)

end Lift30
