/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Local.LocalCollapse

/-!
# From both orientations of a skew product to centered integer windows
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
namespace Directions.BandGap.Lift

variable {f : ℤ → ℝ}

theorem axisMean_zero_enlarge (hf : ∀ i, 0 ≤ f i)
    (h : Tendsto (fun n => axisMean 1 n f) atTop (𝓝 0)) (R : ℕ) :
    Tendsto (fun n => axisMean R n f) atTop (𝓝 0) := by
  have ht : Tendsto (fun n => (R+1)*n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n (Nat.succ_pos R)) tendsto_id
  have he := (h.comp ht).const_mul (↑(R+1):ℝ)
  rw [mul_zero] at he
  refine squeeze_zero' (Eventually.of_forall fun _ => axisMean_nonneg hf _ _) ?_ he
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hs : intWindow R n ⊆ intWindow 1 ((R+1)*n) := by
    intro i hi
    simp only [intWindow,Finset.mem_Icc,one_mul] at hi ⊢
    have hh : R*n ≤ (R+1)*n := Nat.mul_le_mul_right n (Nat.le_succ R)
    omega
  simp only [Function.comp_apply,axisMean]
  rw [Nat.cast_mul,← mul_div_assoc,mul_div_mul_left _ _ (by positivity)]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg hs
    (fun i _ _ => hf i)) (Nat.cast_nonneg _)

theorem axisMean_zero_both (hf : ∀ i, 0 ≤ f i)
    (hp : Tendsto (fun n : ℕ =>
      (∑ i ∈ Finset.range (n+1), f i)/(↑(n+1):ℝ)) atTop (𝓝 0))
    (hn : Tendsto (fun n : ℕ =>
      (∑ i ∈ Finset.range (n+1), f (-(i:ℤ)))/(↑(n+1):ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => axisMean 1 n f) atTop (𝓝 0) := by
  have he := (hp.add hn).const_mul 2
  rw [add_zero,mul_zero] at he
  refine squeeze_zero' (Eventually.of_forall fun _ => axisMean_nonneg hf _ _) ?_ he
  filter_upwards [eventually_gt_atTop 0] with n h
  let T := Finset.range (n+1)
  let A := T.image (fun i : ℕ => (i:ℤ))
  let B := T.image (fun i : ℕ => -(i:ℤ))
  have hu : intWindow 1 n = A ∪ B := by
    ext i
    simp only [intWindow,Finset.mem_Icc,one_mul,A,B,T,Finset.mem_union,Finset.mem_image,
      Finset.mem_range]
    constructor
    · intro hi
      rcases le_or_gt 0 i with h'|h'
      · exact Or.inl ⟨i.toNat,by omega,by omega⟩
      exact Or.inr ⟨(-i).toNat,by omega,by omega⟩
    rintro (⟨k,hk,rfl⟩|⟨k,hk,rfl⟩) <;> omega
  have h₁ : (∑ i ∈ A, f i) = ∑ i ∈ T, f i :=
    Finset.sum_image Nat.cast_injective.injOn
  have h₂ : (∑ i ∈ B, f i) = ∑ i ∈ T, f (-(i:ℤ)) :=
    Finset.sum_image (neg_injective.comp Nat.cast_injective).injOn
  rw [axisMean,hu,← add_div,← h₁,← h₂,← Finset.sum_union_inter]
  let a := ∑ i ∈ A ∪ B, f i
  let b := ∑ i ∈ A ∩ B, f i
  have ha : 0 ≤ a := Finset.sum_nonneg (fun i _ => hf i)
  have hb : 0 ≤ b := Finset.sum_nonneg (fun i _ => hf i)
  change a/(n:ℝ) ≤ 2*((a+b)/(↑(n+1):ℝ))
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),Nat.cast_add,Nat.cast_one]
  have h' : 1 ≤ (n:ℝ) := by exact_mod_cast h
  nlinarith only [mul_nonneg hb (Nat.cast_nonneg (α := ℝ) n),mul_le_mul_of_nonneg_left h' ha]

theorem axisMean_neg (f : ℤ → ℝ) (R n : ℕ) :
    axisMean R n (fun i => f (-i)) = axisMean R n f := by
  unfold axisMean
  congr 1
  apply Finset.sum_nbij' Neg.neg Neg.neg
  · intro i hi
    simpa only [intWindow_mem,Int.cast_neg,abs_neg] using hi
  · intro i hi
    simpa only [intWindow_mem,Int.cast_neg,abs_neg] using hi
  · exact fun _ _ => neg_neg _
  · exact fun _ _ => neg_neg _
  exact fun _ _ => rfl

end Directions.BandGap.Lift
