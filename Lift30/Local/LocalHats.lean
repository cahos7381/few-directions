module

public import Lift30.Local.LocalColumns
/-!
# A fixed countable family of mark tests

At each scale the first finitely many weights sum to one on a given
compact set and to at most one everywhere. Thus there is a single
countable list of stationary observables before any sample is chosen.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
namespace Directions.BandGap.Lift

variable {X : Type*} [MetricSpace X]

def markRadius (n : ℕ) : ℝ := 1/((n:ℝ)+1)

theorem markRadius_pos (n : ℕ) : 0 < markRadius n := by unfold markRadius; positivity

def markHat (n : ℕ) (p x : X) : ℝ := max 0 (min 1 (2 - 2*dist x p/markRadius n))

theorem markHat_nonneg (n : ℕ) (p x : X) : 0 ≤ markHat n p x := le_max_left _ _

theorem markHat_le (n : ℕ) (p x : X) : markHat n p x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

theorem markHat_one {n : ℕ} {p x : X} (h : dist x p < markRadius n/2) :
    markHat n p x = 1 := by
  have he : 2*dist x p/markRadius n < 1 :=
    (div_lt_iff₀ (markRadius_pos n)).mpr (by linarith)
  rw [markHat,min_eq_left (by linarith),max_eq_right zero_le_one]

theorem markHat_zero {n : ℕ} {p x : X} (h : markRadius n ≤ dist x p) :
    markHat n p x = 0 := by
  have he : 2 ≤ 2*dist x p/markRadius n :=
    (le_div_iff₀ (markRadius_pos n)).mpr (by linarith)
  exact max_eq_left (min_le_of_right_le (by linarith))

theorem continuous_markHat (n : ℕ) (p : X) : Continuous (markHat n p) :=
  continuous_const.max (continuous_const.min (continuous_const.sub
    ((continuous_const.mul (continuous_id.dist continuous_const)).div_const _)))

def markWeight (c : ℕ → X) (n j : ℕ) (x : X) : ℝ :=
  markHat n (c j) x * ∏ k ∈ Finset.range j, (1-markHat n (c k) x)

theorem continuous_markWeight (c : ℕ → X) (n j : ℕ) : Continuous (markWeight c n j) :=
  (continuous_markHat n (c j)).mul (continuous_finsetProd _ (fun k _ =>
    continuous_const.sub (continuous_markHat n (c k))))

theorem markWeight_nonneg (c : ℕ → X) (n j : ℕ) (x : X) : 0 ≤ markWeight c n j x :=
  mul_nonneg (markHat_nonneg _ _ _)
    (Finset.prod_nonneg (fun _ _ => sub_nonneg.mpr (markHat_le _ _ _)))

theorem markWeight_dist {c : ℕ → X} {n j : ℕ} {x : X} (h : markWeight c n j x ≠ 0) :
    dist x (c j) < markRadius n := by
  by_contra! hle
  exact h (by rw [markWeight,markHat_zero hle,zero_mul])

theorem markWeight_sum (c : ℕ → X) (n m : ℕ) (x : X) :
    ∑ j ∈ Finset.range m, markWeight c n j x =
      1-∏ k ∈ Finset.range m, (1-markHat n (c k) x) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ,ih,Finset.prod_range_succ,markWeight]
    ring

theorem markWeight_sum_le (c : ℕ → X) (n m : ℕ) (x : X) :
    ∑ j ∈ Finset.range m, markWeight c n j x ≤ 1 := by
  rw [markWeight_sum]
  exact sub_le_self _ (Finset.prod_nonneg (fun k _ => sub_nonneg.mpr (markHat_le _ _ _)))

theorem markWeight_bound (c : ℕ → X) (n j : ℕ) (x : X) : |markWeight c n j x| ≤ 1 := by
  rw [abs_of_nonneg (markWeight_nonneg _ _ _ _)]
  exact (Finset.single_le_sum (f := fun k => markWeight c n k x)
    (fun k _ => markWeight_nonneg c n k x) (Finset.mem_range.mpr (Nat.lt_succ_self j))).trans
    (markWeight_sum_le _ _ _ _)

theorem markWeight_cover {c : ℕ → X} (hc : DenseRange c) {K : Set X}
    (hk : IsCompact K) (n : ℕ) :
    ∃ m : ℕ, ∀ x ∈ K, ∑ j ∈ Finset.range m, markWeight c n j x = 1 := by
  let U (i : ℕ) := Metric.ball (c i) (markRadius n/2)
  obtain ⟨t,ht⟩ := hk.elim_finite_subcover U (fun _ => Metric.isOpen_ball)
    (fun x _ => mem_iUnion.mpr (hc.exists_dist_lt x (half_pos (markRadius_pos n))))
  obtain ⟨m,hm⟩ := t.exists_nat_subset_range
  refine ⟨m,fun x hx => ?_⟩
  obtain ⟨i,hi,he⟩ := mem_iUnion₂.mp (ht hx)
  have h₀ : markHat n (c i) x = 1 := markHat_one (Metric.mem_ball.mp he)
  rw [markWeight_sum,Finset.prod_eq_zero (hm hi) (by rw [h₀,sub_self]),sub_zero]

def pairHat (c : ℕ → X) (n : ℕ) (p : ℕ × ℕ) (x : X × X) : ℝ :=
  markWeight c n p.1 x.1 * markWeight c n p.2 x.2

theorem continuous_pairHat (c : ℕ → X) (n : ℕ) (p : ℕ × ℕ) : Continuous (pairHat c n p) :=
  ((continuous_markWeight c n p.1).comp continuous_fst).mul
    ((continuous_markWeight c n p.2).comp continuous_snd)

theorem pairHat_nonneg (c : ℕ → X) (n : ℕ) (p : ℕ × ℕ) (x : X × X) :
    0 ≤ pairHat c n p x :=
  mul_nonneg (markWeight_nonneg _ _ _ _) (markWeight_nonneg _ _ _ _)

theorem pairHat_bound (c : ℕ → X) (n : ℕ) (p : ℕ × ℕ) (x : X × X) :
    |pairHat c n p x| ≤ 1 := by
  rw [pairHat,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (markWeight_bound _ _ _ _)).trans
    (markWeight_bound _ _ _ _)

theorem pairHat_dist {c : ℕ → X} {n : ℕ} {p : ℕ × ℕ} {x : X × X}
    (h : pairHat c n p x ≠ 0) : dist x (c p.1,c p.2) < markRadius n := by
  rw [Prod.dist_eq]
  exact max_lt (markWeight_dist (left_ne_zero_of_mul h)) (markWeight_dist (right_ne_zero_of_mul h))

def hatSquare (m : ℕ) := Finset.range m ×ˢ Finset.range m

theorem pairHat_sum (c : ℕ → X) (n m : ℕ) (x : X × X) :
    ∑ p ∈ hatSquare m, pairHat c n p x =
    (∑ i ∈ Finset.range m, markWeight c n i x.1)*(∑ j ∈ Finset.range m, markWeight c n j x.2) := by
  rw [hatSquare,Finset.sum_product,Finset.sum_mul]
  simp only [pairHat,Finset.mul_sum]

theorem pairHat_sum_le (c : ℕ → X) (n m : ℕ) (x : X × X) :
    ∑ p ∈ hatSquare m, pairHat c n p x ≤ 1 := by
  rw [pairHat_sum]
  exact (mul_le_of_le_one_left (Finset.sum_nonneg (fun _ _ => markWeight_nonneg _ _ _ _))
    (markWeight_sum_le _ _ _ _)).trans (markWeight_sum_le _ _ _ _)

theorem pairHat_cover {c : ℕ → X} (hc : DenseRange c) {K : Set (X × X)}
    (hk : IsCompact K) (n : ℕ) :
    ∃ m : ℕ, ∀ x ∈ K, ∑ p ∈ hatSquare m, pairHat c n p x = 1 := by
  obtain ⟨m,hm⟩ := markWeight_cover hc
    ((hk.image continuous_fst).union (hk.image continuous_snd)) n
  refine ⟨m,fun x hx => ?_⟩
  rw [pairHat_sum,hm _ (Or.inl (mem_image_of_mem _ hx)),hm _ (Or.inr (mem_image_of_mem _ hx)),one_mul]

end Directions.BandGap.Lift
