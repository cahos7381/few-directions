module

public import Lift30.Local.LocalProduct
/-!
# Orthogonal sliding cancellations on a space-time grid

The first centering depends on the column. Only the mean of the
absolute spatial block residual over the entire square is needed.
The second centering then removes the column dependence.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
namespace Directions.BandGap.Lift

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {R : ℕ} {f : ℤ → ℤ → ℝ}
    {w : ι → ℤ → ℤ → ℝ}

def gridForward (f : ℤ → ℤ → ℝ) (H : ℕ) (i j : ℤ) :=
  forwardMean (fun a => f a j) H i

def GridCentered (l : Filter ι) (N : ι → ℕ) (R : ℕ) (f : ℤ → ℤ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ H : ℕ, 0 < H ∧ ∀ᶠ n in l,
    squareMean R (N n) (fun i j => |gridForward f H i j|) < ε

theorem GridCentered.comp {κ : Type*} {l' : Filter κ} {s : κ → ι}
    (h : GridCentered l N R f) (hs : Tendsto s l' l) : GridCentered l' (N ∘ s) R f := by
  intro ε hε
  obtain ⟨H,hH,he⟩ := h ε hε
  exact ⟨H,hH,hs.eventually he⟩

theorem squareMean_sub (R M : ℕ) (f g : ℤ → ℤ → ℝ) :
    squareMean R M f-squareMean R M g = squareMean R M (fun i j => f i j-g i j) := by
  unfold squareMean
  rw [← sub_div,← Finset.sum_sub_distrib]

theorem squareMean_const_mul (R M : ℕ) (c : ℝ) (f : ℤ → ℤ → ℝ) :
    c * squareMean R M f = squareMean R M (fun i j => c*f i j) := by
  unfold squareMean
  rw [← mul_div_assoc,Finset.mul_sum]

theorem grid_shift_bound {w : ℤ → ℤ → ℝ} {A B : ℝ}
    (ha : 0 ≤ A) (hf : ∀ i j, |f i j| ≤ A) (hw : ∀ i j, |w i j| ≤ B)
    {u : ℤ → ℝ} (hu : ∀ i j, |w (i+1) j-w i j| ≤ u i) (R : ℕ) {M : ℕ} (hm : 0 < M) :
    |squareMean R M (fun i j => w i j*f (i+1) j)-squareMean R M (fun i j => w i j*f i j)| ≤
      (2*R+1)*((2*(B*A))/(M:ℝ)+A*axisMean R M u) := by
  have hpoint (j : ℤ) :
      |axisMean R M (fun i => w i j*f (i+1) j)-axisMean R M (fun i => w i j*f i j)| ≤
        (2*(B*A))/(M:ℝ)+A*axisMean R M u := by
    apply le_trans (axisMean_shift_bound (f := fun i => f i j) (u := fun i => w i j) ha
      (fun i => hf i j) (fun i => hw i j) R M)
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => hu i j) (Nat.cast_nonneg _)) ha)
  rw [squareMean_flip _ _ (fun i j => w i j*f (i+1) j),
    squareMean_flip _ _ (fun i j => w i j*f i j),squareMean_axis,squareMean_axis]
  have he (a b : ℤ → ℝ) :
      axisMean R M a-axisMean R M b = axisMean R M (fun i => a i-b i) := by
    unfold axisMean
    rw [← sub_div,← Finset.sum_sub_distrib]
  rw [he]
  exact axisMean_abs_bound hm R ((abs_nonneg _).trans (hpoint 0)) hpoint

theorem SlowFamily.grid_step (hw : SlowFamily l N R w) (ht : Tendsto N l atTop)
    {A : ℝ} (ha : 0 ≤ A) (hf : ∀ i j, |f i j| ≤ A) :
    Tendsto (fun n => squareMean R (N n) (fun i j => w n i j*f (i+1) j)-
      squareMean R (N n) (fun i j => w n i j*f i j)) l (𝓝 0) := by
  obtain ⟨B,_,hb⟩ := hw.bounded
  obtain ⟨u,hu,he⟩ := hw.variation
  have ht' : Tendsto (fun n => (N n:ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp ht
  have hx := (tendsto_const_nhds (x := 2*(B*A))).div_atTop ht'
  have hh := (hx.add (he.const_mul A)).const_mul (2*(R:ℝ)+1)
  rw [mul_zero,add_zero,mul_zero] at hh
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hh
  filter_upwards [hb,hu,ht.eventually (eventually_gt_atTop 0)] with n hn hv hN
  exact grid_shift_bound ha hf hn hv R hN

theorem SlowFamily.grid_shift (hw : SlowFamily l N R w) (ht : Tendsto N l atTop)
    {A : ℝ} (ha : 0 ≤ A) (hf : ∀ i j, |f i j| ≤ A) (h : ℕ) :
    Tendsto (fun n => squareMean R (N n) (fun i j => w n i j*f (i+h) j)-
      squareMean R (N n) (fun i j => w n i j*f i j)) l (𝓝 0) := by
  induction h with
  | zero => simpa only [Nat.cast_zero,add_zero,sub_self] using
      (tendsto_const_nhds (x := (0:ℝ)) (f := l))
  | succ h ih =>
    have he := (hw.grid_step (f := fun i j => f (i+h) j) ht ha (fun _ _ => hf _ _)).add ih
    simpa only [add_zero,sub_add_sub_cancel,Nat.cast_succ,
      show ∀ i : ℤ, i+1+h = i+(h+1) from fun i => by omega] using he

theorem SlowFamily.grid_average (hw : SlowFamily l N R w) (ht : Tendsto N l atTop)
    {A : ℝ} (ha : 0 ≤ A) (hf : ∀ i j, |f i j| ≤ A) {H : ℕ} (hH : 0 < H) :
    Tendsto (fun n => squareMean R (N n) (fun i j => w n i j*gridForward f H i j)-
      squareMean R (N n) (fun i j => w n i j*f i j)) l (𝓝 0) := by
  have he := (tendsto_finsetSum (a := fun _ => (0:ℝ))
    (Finset.range H) (fun h _ => hw.grid_shift ht ha hf h)).div_const (H:ℝ)
  simp only [Finset.sum_const_zero,zero_div] at he
  refine he.congr' (Eventually.of_forall fun n => ?_)
  simp only [squareMean,gridForward,forwardMean,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_range,nsmul_eq_mul,← mul_div_assoc,Finset.mul_sum,← Finset.sum_div]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  have hp : (H:ℝ) ≠ 0 := by positivity
  field_simp

theorem SlowFamily.grid_cancel (hw : SlowFamily l N R w) (ht : Tendsto N l atTop)
    {A : ℝ} (ha : 0 ≤ A) (hf : ∀ i j, |f i j| ≤ A) (hc : GridCentered l N R f) :
    Tendsto (fun n => squareMean R (N n) (fun i j => w n i j*f i j)) l (𝓝 0) := by
  obtain ⟨B,hB,hb⟩ := hw.bounded
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨H,hH,hres⟩ := hc ((ε/2)/B) (by positivity)
  have he := Metric.tendsto_nhds.mp (hw.grid_average ht ha hf hH) (ε/2) (half_pos hε)
  filter_upwards [hb,hres,he] with n hn hsmall hd
  rw [Real.dist_eq,sub_zero] at hd ⊢
  have hu : |squareMean R (N n) (fun i j => w n i j*gridForward f H i j)| < ε/2 := by
    apply lt_of_le_of_lt _ ((lt_div_iff₀ hB).mp hsmall)
    unfold squareMean
    rw [abs_div,abs_of_nonneg (sq_nonneg (N n:ℝ)),div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    apply le_trans (Finset.abs_sum_le_sum_abs _ _)
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro p _
    rw [abs_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (hn _ _) (abs_nonneg _)
  rw [abs_lt] at hd hu ⊢
  constructor <;> linarith only [hd,hu]

theorem SlowFamily.column_factor (hw : SlowFamily l N R w)
    (hw' : SlowFamily l N R (fun n j i => w n i j)) (ht : Tendsto N l atTop)
    {A B b : ℝ} {H : ℤ → ℝ} (ha : 0 ≤ A) (hf : ∀ i j, |f i j| ≤ A)
    (hb : 0 ≤ B) (hH : ∀ j, |H j| ≤ B)
    (hc : GridCentered l N R (fun i j => f i j-H j))
    (hc' : BlockCentered l N R (fun j => H j-b)) :
    Tendsto (fun n => squareMean R (N n) (fun i j => w n i j*f i j)-
      b*squareMean R (N n) (w n)) l (𝓝 0) := by
  have h₁ := hw.grid_cancel ht (add_nonneg ha hb)
    (fun i j => (abs_sub (f i j) (H j)).trans (add_le_add (hf i j) (hH j))) hc
  have h₂ := hw'.cancel ht (add_nonneg hb (abs_nonneg b))
    (fun j => (abs_sub (H j) b).trans (add_le_add (hH j) le_rfl))
    (g := fun _ => 1) zero_lt_one (fun _ => by norm_num) hc'
  have hh := h₁.add h₂
  rw [add_zero] at hh
  refine hh.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [squareMean_flip _ _ (fun j i => w n i j*(H j-b)*1)]
  unfold squareMean
  rw [← mul_div_assoc,← add_div,← sub_div,
    Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl (fun p _ => by ring)

end Directions.BandGap.Lift
