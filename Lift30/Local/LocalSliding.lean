module

public import Lift30.Local.LocalRow

/-!
# Weighted averages with small total variation per site

Only single-step variation matters. The weights can be chosen after
seeing an entire sample, even along a sample-dependent subsequence.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
namespace Directions.BandGap.Lift

def axisMean (R M : ℕ) (f : ℤ → ℝ) : ℝ := (∑ i ∈ intWindow R M, f i)/(M:ℝ)

def forwardMean (f : ℤ → ℝ) (H : ℕ) (i : ℤ) : ℝ :=
  (∑ h ∈ Finset.range H, f (i+h))/(H:ℝ)

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {R : ℕ} {f : ℤ → ℝ}
    {w : ι → ℤ → ℝ}

def BlockCentered (l : Filter ι) (N : ι → ℕ) (R : ℕ) (f : ℤ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ H : ℕ, 0 < H ∧ ∀ᶠ n in l,
    axisMean R (N n) (fun i => |forwardMean f H i|) < ε

structure SlowWeight (l : Filter ι) (N : ι → ℕ) (R : ℕ) (w : ι → ℤ → ℝ) : Prop where
  bounded : ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in l, ∀ i, |w n i| ≤ B
  variation : Tendsto (fun n => axisMean R (N n) (fun i => |w n (i+1)-w n i|)) l (𝓝 0)

theorem int_sum_telescope {a b : ℤ} (hab : a ≤ b) (g : ℤ → ℝ) :
    (∑ i ∈ Finset.Icc a b, (g (i+1)-g i)) = g (b+1)-g a := by
  have hh : (∑ i ∈ Finset.Icc a b, g (i+1)) = ∑ i ∈ Finset.Icc (a+1) (b+1), g i := by
    apply Finset.sum_nbij' (fun i => i+1) (fun j => j-1)
    · intro i hi
      simp only [Finset.mem_Icc] at hi ⊢
      omega
    · intro i hi
      simp only [Finset.mem_Icc] at hi ⊢
      omega
    · exact fun i _ => by omega
    · exact fun i _ => by omega
    exact fun i _ => rfl
  have he : insert a (Finset.Icc (a+1) (b+1)) = insert (b+1) (Finset.Icc a b) := by
    ext
    simp only [Finset.mem_insert,Finset.mem_Icc]
    omega
  have ht := congrArg (fun s : Finset ℤ => ∑ i ∈ s, g i) he
  simp only [Finset.sum_insert (show a ∉ Finset.Icc (a+1) (b+1) by simp),
    Finset.sum_insert (show b+1 ∉ Finset.Icc a b by simp)] at ht
  rw [Finset.sum_sub_distrib,hh]
  linarith only [ht]

theorem axisMean_shift_bound {u : ℤ → ℝ} {A B : ℝ}
    (ha : 0 ≤ A) (hf : ∀ i, |f i| ≤ A) (hu : ∀ i, |u i| ≤ B)
    (R M : ℕ) :
    |axisMean R M (fun i => u i*f (i+1))-axisMean R M (fun i => u i*f i)| ≤
      (2*(B*A))/(M:ℝ) + A * axisMean R M (fun i => |u (i+1)-u i|) := by
  let g i := u i*f i
  have hg (i : ℤ) : |g i| ≤ B*A := by
    rw [show g i = u i*f i from rfl,abs_mul]
    exact (mul_le_mul_of_nonneg_left (hf i) (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (hu i) ha)
  have hb : |(∑ i ∈ intWindow R M, (g (i+1)-g i))| ≤ 2*(B*A) := by
    rw [intWindow,int_sum_telescope (by omega),two_mul]
    exact (abs_sub _ _).trans (add_le_add (hg _) (hg _))
  have he : |∑ i ∈ intWindow R M, (u i-u (i+1))*f (i+1)| ≤
      A * (∑ i ∈ intWindow R M, |u (i+1)-u i|) := by
    apply le_trans (Finset.abs_sum_le_sum_abs _ _)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [abs_mul,abs_sub_comm,mul_comm]
    exact mul_le_mul_of_nonneg_right (hf _) (abs_nonneg _)
  unfold axisMean
  rw [← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) M),← mul_div_assoc,← add_div,
    ← Finset.sum_sub_distrib]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg M)
  have hi (i : ℤ) : u i*f (i+1)-u i*f i =
      (g (i+1)-g i)+(u i-u (i+1))*f (i+1) := by dsimp [g]; ring
  simp only [hi,Finset.sum_add_distrib]
  exact (abs_add_le _ _).trans (add_le_add hb he)

theorem SlowWeight.step (hw : SlowWeight l N R w) (ht : Tendsto N l atTop)
    {A : ℝ} (ha : 0 ≤ A) (hf : ∀ i, |f i| ≤ A) :
    Tendsto (fun n => axisMean R (N n) (fun i => w n i*f (i+1))-
      axisMean R (N n) (fun i => w n i*f i)) l (𝓝 0) := by
  obtain ⟨B,_,hb⟩ := hw.bounded
  have ht' : Tendsto (fun n => (N n:ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp ht
  have hx := (tendsto_const_nhds (x := 2*(B*A))).div_atTop ht'
  have hh := hx.add (hw.variation.const_mul A)
  rw [mul_zero,add_zero] at hh
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hh
  filter_upwards [hb] with n hn
  exact axisMean_shift_bound ha hf hn R (N n)

theorem SlowWeight.shift (hw : SlowWeight l N R w) (ht : Tendsto N l atTop)
    {A : ℝ} (ha : 0 ≤ A) (hf : ∀ i, |f i| ≤ A) (h : ℕ) :
    Tendsto (fun n => axisMean R (N n) (fun i => w n i*f (i+h))-
      axisMean R (N n) (fun i => w n i*f i)) l (𝓝 0) := by
  induction h with
  | zero => simpa only [Nat.cast_zero,add_zero,sub_self] using
      (tendsto_const_nhds (x := (0:ℝ)) (f := l))
  | succ h ih =>
    have he := (hw.step (f := fun i => f (i+h)) ht ha (fun i => hf _)).add ih
    simpa only [add_zero,sub_add_sub_cancel,Nat.cast_succ,
      show ∀ i : ℤ, i+1+h = i+(h+1) from fun i => by omega] using he

theorem SlowWeight.average (hw : SlowWeight l N R w) (ht : Tendsto N l atTop)
    {A : ℝ} (ha : 0 ≤ A) (hf : ∀ i, |f i| ≤ A) {H : ℕ} (hH : 0 < H) :
    Tendsto (fun n => axisMean R (N n) (fun i => w n i*forwardMean f H i)-
      axisMean R (N n) (fun i => w n i*f i)) l (𝓝 0) := by
  have he := (tendsto_finsetSum (a := fun _ => (0:ℝ))
    (Finset.range H) (fun h _ => hw.shift ht ha hf h)).div_const (H:ℝ)
  simp only [Finset.sum_const_zero,zero_div] at he
  refine he.congr' (Eventually.of_forall fun n => ?_)
  simp only [axisMean,forwardMean,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_range,nsmul_eq_mul,← mul_div_assoc,Finset.mul_sum,← Finset.sum_div]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  have hp : (H:ℝ) ≠ 0 := by positivity
  field_simp

theorem SlowWeight.cancel (hw : SlowWeight l N R w) (ht : Tendsto N l atTop)
    {A : ℝ} (ha : 0 ≤ A) (hf : ∀ i, |f i| ≤ A) (hc : BlockCentered l N R f) :
    Tendsto (fun n => axisMean R (N n) (fun i => w n i*f i)) l (𝓝 0) := by
  obtain ⟨B,hB,hb⟩ := hw.bounded
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨H,hH,hres⟩ := hc ((ε/2)/B) (by positivity)
  have he := Metric.tendsto_nhds.mp (hw.average ht ha hf hH) (ε/2) (half_pos hε)
  filter_upwards [hb,hres,he] with n hn hsmall hd
  rw [Real.dist_eq,sub_zero] at hd ⊢
  have hu : |axisMean R (N n) (fun i => w n i*forwardMean f H i)| < ε/2 := by
    apply lt_of_le_of_lt _ ((lt_div_iff₀ hB).mp hsmall)
    unfold axisMean
    rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (N n)),div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply le_trans (Finset.abs_sum_le_sum_abs _ _)
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    rw [abs_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (hn i) (abs_nonneg _)
  rw [abs_lt] at hd hu ⊢
  constructor <;> linarith only [hd,hu]

end Directions.BandGap.Lift
