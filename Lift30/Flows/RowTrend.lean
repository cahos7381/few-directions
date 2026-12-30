module

public import Lift30.Flows.RowProduct

/-! # Linear asymptotics on a fixed row control all moving centers -/

@[expose] public section
noncomputable section
namespace Lift30.Row
open Filter Topology Finset MeasureTheory

/-- Two-sided asymptotic slope. -/
def Trend (u : ℤ → ℝ) (a : ℝ) : Prop :=
  Tendsto (fun i : ℕ => u i/(i:ℝ)) atTop (𝓝 a) ∧
  Tendsto (fun i : ℕ => (-u (-(i:ℤ)))/(i:ℝ)) atTop (𝓝 a)

theorem uniform_linear {u : ℕ → ℝ} {a : ℝ}
    (hu : Tendsto (fun i : ℕ => u i/(i:ℝ)) atTop (𝓝 a))
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) (A : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ i ≤ A*N n, |u i - (i:ℝ)*a| ≤ ε*N n := by
  let δ := ε/((A:ℝ)+1)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨M,hM⟩ := eventually_atTop.mp ((eventually_gt_atTop 0).and
    ((Metric.tendsto_nhds.mp hu) _ hδ))
  let C := ∑ i ∈ range M, |u i - (i:ℝ)*a|
  have hC := ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp hN).const_div_atTop C
  filter_upwards [hN.eventually (eventually_gt_atTop 0),hC.eventually_lt_const hε]
    with n hn hs
  intro i hi
  by_cases h : M ≤ i
  · obtain ⟨hi₀,hd⟩ := hM i h
    have hp : (0:ℝ) < i := by positivity
    have hi' : (i:ℝ) ≤ (A:ℝ)*N n := by exact_mod_cast hi
    rw [Real.dist_eq,div_sub' hp.ne',abs_div,abs_of_pos hp] at hd
    have hδ' : δ*((A:ℝ)+1) = ε := div_mul_cancel₀ _ (by positivity)
    apply ((div_lt_iff₀ hp).mp hd).le.trans
    apply (mul_le_mul_of_nonneg_left hi' hδ.le).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  · have hb : |u i - (i:ℝ)*a| ≤ C := single_le_sum (f:=fun j => |u j - (j:ℝ)*a|)
      (fun _ _ => abs_nonneg _) (mem_range.mpr (not_le.mp h))
    exact hb.trans ((div_lt_iff₀ (by positivity : (0:ℝ) < N n)).mp hs).le

variable {u : ℤ → ℝ} {a : ℝ} {N : ℕ → ℕ} {r : ℕ → ℤ} {B : ℕ}

theorem Trend.uniform (hu : Trend u a) (hN : Tendsto N atTop atTop)
    (A : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ i ∈ axis (A*N n), |u i - (i:ℝ)*a| ≤ ε*N n := by
  filter_upwards [uniform_linear hu.1 hN A hε,uniform_linear hu.2 hN A hε] with n hp hm
  intro i hi
  rw [axis,mem_Icc] at hi
  by_cases h : 0 ≤ i
  · have h' := hp i.toNat (by omega)
    rw [Int.toNat_of_nonneg h,← Int.cast_natCast,Int.toNat_of_nonneg h] at h'
    exact h'
  · have h' := hm (-i).toNat (by omega)
    have h0 : 0 ≤ -i := by omega
    rw [Int.toNat_of_nonneg h0,neg_neg,← Int.cast_natCast,Int.toNat_of_nonneg h0,
      Int.cast_neg,neg_mul,neg_sub_neg,abs_sub_comm] at h'
    exact h'

theorem axis_add {A B : ℕ} {r i : ℤ} {N : ℕ} (hr : r ∈ axis (B*N))
    (hi : i ∈ axis (A*N)) : r+i ∈ axis ((A+B)*N) := by
  simp only [axis,mem_Icc,add_mul,Nat.cast_add] at *
  omega

theorem Trend.increments (hu : Trend u a) (hN : Tendsto N atTop atTop)
    (hr : ∀ᶠ n in atTop, r n ∈ axis (B*N n)) (A : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ i ∈ axis (A*N n),
      |(u (r n+i)-u (r n)) - (i:ℝ)*a| ≤ ε*N n := by
  filter_upwards [hr,hu.uniform hN (A+B) (half_pos hε),hu.uniform hN B (half_pos hε)]
    with n hn h1 h2
  intro i hi
  have hs := h1 _ (axis_add hn hi)
  rw [Int.cast_add] at hs
  have h0 := h2 _ hn
  rw [show (u (r n+i)-u (r n)) - (i:ℝ)*a =
    (u (r n+i)-((r n:ℝ)+i)*a)-(u (r n)-(r n:ℝ)*a) by ring]
  exact (abs_sub _ _).trans (by linarith)

theorem Trend.positions (hu : Trend u 1) (hN : Tendsto N atTop atTop)
    (hr : ∀ᶠ n in atTop, r n ∈ axis (B*N n)) (A : ℕ) :
    PositionLaw A N (fun n i => (u (r n+i)-(r n:ℝ))/(N n:ℝ)) := by
  intro ε hε
  filter_upwards [hr,hu.uniform hN (A+B) hε,hN.eventually (eventually_gt_atTop 0)]
    with n hn h1 hpos
  intro i hi
  have hs := h1 _ (axis_add hn hi)
  rw [Int.cast_add,mul_one,← sub_sub] at hs
  have hp : (0:ℝ) < N n := by positivity
  rw [← sub_div,abs_div,abs_of_pos hp]
  exact (div_le_iff₀ hp).mpr hs

theorem Trend.relative_positions (hu : Trend u 1) (hN : Tendsto N atTop atTop)
    (hr : ∀ᶠ n in atTop, r n ∈ axis (B*N n)) (A : ℕ) :
    PositionLaw A N (fun n i => (u (r n+i)-u (r n))/(N n:ℝ)) := by
  intro ε hε
  filter_upwards [hu.increments hN hr A hε,hN.eventually (eventually_gt_atTop 0)]
    with n hn hpos
  intro i hi
  have hs := hn _ hi
  rw [mul_one] at hs
  have hp : (0:ℝ) < N n := by positivity
  rw [← sub_div,abs_div,abs_of_pos hp]
  exact (div_le_iff₀ hp).mpr hs

end Lift30.Row
