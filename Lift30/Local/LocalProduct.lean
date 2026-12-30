module

public import Lift30.Local.LocalSliding
/-!
# Two sliding cancellations for ordered particle pairs

A change in the first rank is controlled uniformly in the second
rank, as is the case for the normalized difference of two marks.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
namespace Directions.BandGap.Lift

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {R : ℕ} {f g : ℤ → ℝ}
    {w : ι → ℤ → ℤ → ℝ}

def squareMean (R M : ℕ) (w : ℤ → ℤ → ℝ) : ℝ :=
  (∑ p ∈ intWindow R M ×ˢ intWindow R M, w p.1 p.2)/(M:ℝ)^2

theorem squareMean_axis (R M : ℕ) (w : ℤ → ℤ → ℝ) :
    squareMean R M w = axisMean R M (fun i => axisMean R M (w i)) := by
  unfold squareMean axisMean
  rw [Finset.sum_product,← Finset.sum_div,div_div,sq]

theorem squareMean_flip (R M : ℕ) (w : ℤ → ℤ → ℝ) :
    squareMean R M w = squareMean R M (fun j i => w i j) := by
  unfold squareMean
  rw [Finset.sum_product,Finset.sum_product,Finset.sum_comm]

theorem axisMean_abs_bound {M : ℕ} (hM : 0 < M) (R : ℕ) {B : ℝ}
    (hb : 0 ≤ B) (hf : ∀ i, |f i| ≤ B) :
    |axisMean R M f| ≤ (2*R+1)*B := by
  rw [axisMean,abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) M)]
  apply le_trans _ (mul_le_mul_of_nonneg_right (intWindow_ratio R hM) hb)
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  apply le_trans (Finset.sum_le_sum (g := fun _ => B) (fun _ _ => hf _))
  rw [Finset.sum_const,nsmul_eq_mul]

structure SlowFamily (l : Filter ι) (N : ι → ℕ) (R : ℕ)
    (w : ι → ℤ → ℤ → ℝ) : Prop where
  bounded : ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in l, ∀ i j, |w n i j| ≤ B
  variation : ∃ u : ι → ℤ → ℝ,
    (∀ᶠ n in l, ∀ i j, |w n (i+1) j-w n i j| ≤ u n i) ∧
    Tendsto (fun n => axisMean R (N n) (u n)) l (𝓝 0)

theorem SlowFamily.collapse (hw : SlowFamily l N R w) (ht : Tendsto N l atTop)
    {C : ℝ} (hc : 0 < C) (hg : ∀ j, |g j| ≤ C) :
    SlowWeight l N R (fun n i => axisMean R (N n) (fun j => w n i j*g j)) := by
  obtain ⟨B,hB,hb⟩ := hw.bounded
  have hn := ht.eventually (eventually_gt_atTop 0)
  constructor
  · refine ⟨(2*R+1)*(B*C),by positivity,?_⟩
    filter_upwards [hb,hn] with n hw hN
    intro i
    apply axisMean_abs_bound hN R (mul_nonneg hB.le hc.le)
    intro j
    rw [abs_mul]
    exact mul_le_mul (hw i j) (hg j) (abs_nonneg _) hB.le
  obtain ⟨u,hu,he⟩ := hw.variation
  have hh := he.const_mul ((2*R+1)*C)
  rw [mul_zero] at hh
  refine squeeze_zero' (Eventually.of_forall fun n => div_nonneg
    (Finset.sum_nonneg fun _ _ => abs_nonneg _) (Nat.cast_nonneg _)) ?_ hh
  filter_upwards [hu,hn] with n hvar hN
  have hdiff (i : ℤ) :
      |axisMean R (N n) (fun j => w n (i+1) j*g j)-axisMean R (N n) (fun j => w n i j*g j)| ≤
        (2*R+1)*C*u n i := by
    have hpos := (abs_nonneg _).trans (hvar i 0)
    rw [mul_assoc]
    unfold axisMean
    rw [← sub_div,← Finset.sum_sub_distrib]
    apply axisMean_abs_bound (f := fun j => w n (i+1) j*g j-w n i j*g j)
      hN R (mul_nonneg hc.le hpos)
    intro j
    rw [← sub_mul,abs_mul,mul_comm]
    exact mul_le_mul (hg j) (hvar i j) (abs_nonneg _) hc.le
  unfold axisMean
  rw [← mul_div_assoc,Finset.mul_sum]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun i _ => hdiff i)) (Nat.cast_nonneg _)

theorem SlowFamily.cancel (hw : SlowFamily l N R w) (ht : Tendsto N l atTop)
    {A B : ℝ} (ha : 0 ≤ A) (hf : ∀ i, |f i| ≤ A) (hb : 0 < B) (hg : ∀ j, |g j| ≤ B)
    (hc : BlockCentered l N R f) :
    Tendsto (fun n => squareMean R (N n) (fun i j => w n i j*f i*g j)) l (𝓝 0) := by
  refine ((hw.collapse ht hb hg).cancel ht ha hf hc).congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [squareMean_axis]
  congr 1
  funext i
  unfold axisMean
  rw [div_mul_eq_mul_div,Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl (fun j _ => by ring)

theorem SlowFamily.factor (hw : SlowFamily l N R w)
    (hw' : SlowFamily l N R (fun n j i => w n i j)) (ht : Tendsto N l atTop)
    {A B a b : ℝ} (ha : 0 ≤ A) (hf : ∀ i, |f i| ≤ A) (hb : 0 < B) (hg : ∀ j, |g j| ≤ B)
    (hc : BlockCentered l N R (fun i => f i-a)) (hc' : BlockCentered l N R (fun i => g i-b)) :
    Tendsto (fun n => squareMean R (N n) (fun i j => w n i j*f i*g j)-
      (a*b)*squareMean R (N n) (w n)) l (𝓝 0) := by
  have h₁ := hw.cancel ht (add_nonneg ha (abs_nonneg a))
    (fun i => (abs_sub (f i) a).trans (add_le_add (hf i) le_rfl)) hb hg hc
  have h₂ := hw'.cancel ht (add_nonneg hb.le (abs_nonneg b))
    (fun i => (abs_sub (g i) b).trans (add_le_add (hg i) le_rfl))
    (g := fun _ => 1) zero_lt_one (fun _ => by norm_num) hc'
  have hh := h₁.add (h₂.const_mul a)
  rw [mul_zero,add_zero] at hh
  refine hh.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [squareMean_flip _ _ (fun j i => w n i j*(g j-b)*1)]
  unfold squareMean
  rw [← mul_div_assoc,← mul_div_assoc,← add_div,← sub_div,
    Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl (fun p _ => by ring)

end Directions.BandGap.Lift
