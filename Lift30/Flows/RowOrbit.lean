module

public import Lift30.Flows.RowTrend
public import Mathlib.Dynamics.BirkhoffSum.NormedSpace

/-! # A fixed two-sided Birkhoff law supplies every moving-window rank test -/

@[expose] public section
noncomputable section
namespace Lift30.Row
open Filter Topology Finset MeasureTheory

def primitive (g : ℤ → ℝ) : ℤ → ℝ
  | .ofNat n => ∑ i ∈ range n, g i
  | .negSucc n => -(∑ i ∈ range (n+1), g (-(i:ℤ)-1))

theorem primitive_nat (g : ℤ → ℝ) (n : ℕ) : primitive g n = ∑ i ∈ range n, g i := rfl

theorem primitive_neg (g : ℤ → ℝ) (n : ℕ) :
    primitive g (-(n:ℤ)) = -(∑ i ∈ range n, g (-(i:ℤ)-1)) := by
  cases n with
  | zero => simp [primitive]
  | succ _ => rfl

theorem primitive_succ (g : ℤ → ℝ) (i : ℤ) :
    primitive g (i+1) - primitive g i = g i := by
  by_cases hi : 0 ≤ i
  · obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le hi
    rw [← Nat.cast_succ,primitive_nat,primitive_nat,sum_range_succ,add_sub_cancel_left]
  · have hh : i = -(((-i-1).toNat+1:ℕ):ℤ) := by omega
    generalize (-i-1).toNat = n at hh
    rw [hh,show -((n+1:ℕ):ℤ)+1 = -(n:ℤ) by omega,primitive_neg,primitive_neg,
      sum_range_succ,show -((n+1:ℕ):ℤ) = -(n:ℤ)-1 by omega]
    ring

theorem primitive_forward (g : ℤ → ℝ) (r : ℤ) (L : ℕ) :
    (∑ i ∈ range L, g (r+i)) = primitive g (r+L)-primitive g r := by
  have h := sum_range_sub (fun i => primitive g (r+i)) L
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,add_zero,← add_assoc,primitive_succ] at h
  exact h

theorem primitive_reverse (g : ℤ → ℝ) (r : ℤ) (L : ℕ) :
    (∑ i ∈ range L, g (r+(-(i:ℤ)-1))) = primitive g r - primitive g (r+(-(L:ℤ))) := by
  have h := sum_range_sub' (fun i => primitive g (r+(-(i:ℤ)))) L
  have hh : ∀ i : ℕ, primitive g (r+(-(i:ℤ))) - primitive g (r+(-((i+1:ℕ):ℤ))) =
      g (r+(-(i:ℤ)-1)) := by
    intro i
    simpa only [show r+(-((i+1:ℕ):ℤ)) = r+(-(i:ℤ)-1) by omega,
      show r+(-(i:ℤ)-1)+1 = r+(-(i:ℤ)) by omega] using
      primitive_succ g (r+(-(i:ℤ)-1))
  simp only [hh,Nat.cast_zero,neg_zero,add_zero] at h
  exact h

variable {K : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K]

def RowLaw (v : ℤ → K) (ν : Measure K) : Prop :=
  ∀ g : C(K,ℝ),
    Tendsto (fun n => (∑ i ∈ range n, g (v i))/(n:ℝ)) atTop (𝓝 (∫ y, g y ∂ν)) ∧
    Tendsto (fun n => (∑ i ∈ range n, g (v (-(i:ℤ))))/(n:ℝ)) atTop (𝓝 (∫ y, g y ∂ν))

variable {v : ℤ → K} {ν : Measure K}

omit [CompactSpace K] in
theorem RowLaw.of_birkhoff {Ω : Type*} {T S : Ω → Ω} {ω : Ω} {f : Ω → K}
    (hT : ∀ g : C(K,ℝ), Tendsto (fun n => birkhoffAverage ℝ T (g ∘ f) n ω)
      atTop (𝓝 (∫ y, g y ∂ν)))
    (hS : ∀ g : C(K,ℝ), Tendsto (fun n => birkhoffAverage ℝ S (g ∘ f) n ω)
      atTop (𝓝 (∫ y, g y ∂ν)))
    (hv : ∀ i : ℕ, v i = f (T^[i] ω)) (hw : ∀ i : ℕ, v (-(i:ℤ)) = f (S^[i] ω)) :
    RowLaw v ν := by
  intro g
  constructor
  · simpa only [hv,birkhoffAverage,birkhoffSum,Function.comp_apply,smul_eq_mul,div_eq_inv_mul]
      using hT g
  · simpa only [hw,birkhoffAverage,birkhoffSum,Function.comp_apply,smul_eq_mul,div_eq_inv_mul]
      using hS g

theorem RowLaw.trend (hv : RowLaw v ν) (g : C(K,ℝ)) :
    Trend (primitive (g ∘ v)) (∫ y, g y ∂ν) := by
  refine ⟨(hv g).1,?_⟩
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn g.continuous.continuousOn
  have hb : Tendsto (fun n : ℕ => g (v (-(n:ℤ)))/(n:ℝ)) atTop (𝓝 0) := by
    apply squeeze_zero_norm _ (tendsto_natCast_atTop_atTop.const_div_atTop C)
    intro n
    rw [norm_div,Real.norm_natCast]
    exact div_le_div_of_nonneg_right (hC _ (Set.mem_univ _)) (Nat.cast_nonneg _)
  have hc := (tendsto_natCast_atTop_atTop.const_div_atTop (g (v 0)))
  have ht := ((hv g).2.add hb).sub hc
  rw [add_zero,sub_zero] at ht
  refine ht.congr' (Eventually.of_forall ?_)
  intro n
  dsimp only
  rw [primitive_neg,neg_neg,← add_div,← sub_div,← sum_range_succ (fun i => g (v (-(i:ℤ)))),
    sum_range_succ',Nat.cast_zero,neg_zero,add_sub_cancel_right]
  simp only [Function.comp_apply,Nat.cast_add,Nat.cast_one,neg_add_rev,sub_eq_add_neg,
    add_comm]

theorem RowLaw.moving (hv : RowLaw v ν) {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {r : ℕ → ℤ} {B : ℕ} (hr : ∀ᶠ n in atTop, r n ∈ axis (B*N n)) (A : ℕ) :
    TwoSidedLaw A N (fun n i => v (r n+i)) ν := by
  constructor
  · intro g ε hε
    filter_upwards [(hv.trend g).increments hN hr A hε] with n hn
    intro L hL
    have hh := hn L (by simp only [axis,mem_Icc]; omega)
    rw [← primitive_forward,Int.cast_natCast] at hh
    exact hh
  · intro g ε hε
    filter_upwards [(hv.trend g).increments hN hr A hε] with n hn
    intro L hL
    have hh := hn (-(L:ℤ)) (by simp only [axis,mem_Icc]; omega)
    rw [Int.cast_neg,Int.cast_natCast,neg_mul,← neg_sub (primitive (g ∘ v) (r n)),
      ← primitive_reverse,neg_sub_neg,abs_sub_comm] at hh
    exact hh

end Lift30.Row
