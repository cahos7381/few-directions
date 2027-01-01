/-
Few Directions Project. Apache-2.0.
-/
module

public import Grid31.Grid.GridBudget
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Data.Nat.Sqrt

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Grid

/-! Counting on a quadratic window by label and side of the vertex. -/

variable {ι : Type*} {S : Finset ι} {M N : ℕ}
  {X Y : ι → ℤ} {A B D : ℤ}

/-- A coordinate in the lattice box expressed in the compressed parameter. -/
structure Window (S : Finset ι) (X Y : ι → ℤ) (M N : ℕ) (A B D : ℤ) : Prop where
  bounds : ∀ i ∈ S, 0 ≤ Y i ∧ Y i ≤ (N:ℤ)
  curve : ∀ i ∈ S, (M:ℤ)*Y i = A*(X i)^2+B*X i+D

def side (A B s : ℤ) := decide (0 ≤ 2*A*s+B)

theorem side_bound {s t : ℤ} (hs : side A B s = side A B t) :
    |A*(s-t)| ≤ |A*(s+t)+B| := by
  have hh : 0 ≤ (2*A*s+B)*(2*A*t+B) := by
    by_cases h : 0 ≤ 2*A*s+B
    · have h' : 0 ≤ 2*A*t+B := by simpa [side,h] using hs.symm
      exact mul_nonneg h h'
    · have h' : 2*A*t+B < 0 := by simpa [side,h] using hs.symm
      exact mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge h) h'.le
  apply sq_le_sq.mp
  nlinarith only [hh]

theorem Window.spread (w : Window S X Y M N A B D) {i j : ι} (hi : i ∈ S) (hj : j ∈ S)
    (hs : side A B (X i) = side A B (X j)) :
    A.natAbs * (X i-X j).natAbs^2 ≤ M*N := by
  have h0 := w.bounds i hi
  have h1 := w.bounds j hj
  have hv : |Y i-Y j| ≤ (N:ℤ) := abs_le.mpr (by omega)
  have he : (A*(X i+X j)+B)*(X i-X j) = (M:ℤ)*(Y i-Y j) := by
    linear_combination w.curve j hj - w.curve i hi
  have hh : |A| * |X i-X j|^2 ≤ (M:ℤ)*N := by
    calc
      _ = |A*(X i-X j)| * |X i-X j| := by rw [abs_mul];ring
      _ ≤ |A*(X i+X j)+B| * |X i-X j| :=
        mul_le_mul_of_nonneg_right (side_bound hs) (abs_nonneg _)
      _ = (M:ℤ)*|Y i-Y j| := by rw [← abs_mul,he,abs_mul,abs_of_nonneg (Int.natCast_nonneg _)]
      _ ≤ _ := mul_le_mul_of_nonneg_left hv (Int.natCast_nonneg _)
  simp only [Int.abs_eq_natAbs] at hh
  exact_mod_cast hh

def width (N V : ℕ) := Nat.sqrt (N/V)

theorem width_le (N V : ℕ) : V * (width N V)^2 ≤ N := by
  rw [mul_comm,pow_two]
  exact (Nat.mul_le_mul_right V (Nat.sqrt_le (N/V))).trans (Nat.div_mul_le_self _ _)

theorem le_width {s t : ℤ} (hm : 0 < M) (ha : A ≠ 0) (hs : (M:ℤ) ∣ s-t)
    (hh : A.natAbs*(s-t).natAbs^2 ≤ M*N) :
    ((s-t)/M).natAbs ≤ width N (M*A.natAbs) := by
  apply Nat.le_sqrt.mpr
  apply (Nat.le_div_iff_mul_le (Nat.mul_pos hm (Int.natAbs_pos.mpr ha))).mpr
  have he : ((s-t)/M).natAbs * M = (s-t).natAbs := by
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using
      congrArg Int.natAbs (Int.ediv_mul_cancel hs)
  apply Nat.le_of_mul_le_mul_left _ hm
  rw [← he] at hh
  exact le_trans (le_of_eq (by ring)) hh

theorem spine_count (hm : 0 < M) (ha : A ≠ 0) (hx : Set.InjOn X ↑S)
    (hs : ∀ i ∈ S, ∀ j ∈ S, (M:ℤ) ∣ X i-X j ∧
      A.natAbs * (X i-X j).natAbs^2 ≤ M*N) :
    S.card ≤ width N (M*A.natAbs)+1 := by
  rcases S.eq_empty_or_nonempty with rfl|hne
  · simp
  obtain ⟨j,hj,hmin⟩ := S.exists_min_image X hne
  let f (i : ι) := ((X i-X j)/M).natAbs
  have he (i : ι) (hi : i ∈ S) : (f i:ℤ)*M = X i-X j := by
    have hnn : 0 ≤ (X i-X j)/(M:ℤ) :=
      Int.ediv_nonneg (sub_nonneg.mpr (hmin i hi)) (Int.natCast_nonneg _)
    dsimp only [f]
    rw [Int.natAbs_of_nonneg hnn]
    exact Int.ediv_mul_cancel (hs i hi j hj).1
  refine (card_le_card_of_injOn (t:=range (width N (M*A.natAbs)+1)) f ?_ ?_).trans_eq
    (card_range _)
  · intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_le
      (le_width hm ha (hs i hi j hj).1 (hs i hi j hj).2))
  · intro i hi k hk h
    apply hx hi hk
    have := he i hi
    rw [h,he k hk] at this
    omega

def used (S : Finset ι) (X : ι → ℤ) (M : ℕ) := S.image (fun i => code M (X i))

theorem used_sub : used S X M ⊆ M.primeFactors.powerset := by
  apply image_subset_iff.mpr
  exact fun _ _ => code_mem _ _

theorem used_le : (used S X M).card ≤ labels M :=
  (card_le_card used_sub).trans_eq (card_powerset _)

/-- The compressed parameterization with the common spacing property.
The zero parameter is one of the lattice points chosen as reference. -/
structure Chart (S : Finset ι) (X : ι → ℤ) (M N : ℕ) : Prop where
  pos : 0 < M
  size : M ≤ N^40
  inj : Set.InjOn X ↑S
  zero : ∃ i ∈ S, X i = 0
  step : ∀ i ∈ S, ∀ j ∈ S, code M (X i) = code M (X j) → (M:ℤ) ∣ X i-X j

theorem Window.count (w : Window S X Y M N A B D) (c : Chart S X M N) (ha : A ≠ 0) :
    S.card ≤ (width N (M*A.natAbs)+1)*(2*(used S X M).card) := by
  let f (i : ι) := (side A B (X i),code M (X i))
  let T := (univ : Finset Bool) ×ˢ used S X M
  have ht (i : ι) (hi : i ∈ S) : f i ∈ T :=
    mem_product.mpr ⟨mem_univ _,mem_image_of_mem _ hi⟩
  rw [show 2*(used S X M).card = T.card by simp [T]]
  apply card_le_mul_card_image_of_maps_to ht
  intro z _
  refine spine_count c.pos ha (c.inj.mono (coe_subset.mpr (filter_subset ..))) ?_
  intro i hi j hj
  obtain ⟨hi,hi'⟩ := mem_filter.mp hi
  obtain ⟨hj,hj'⟩ := mem_filter.mp hj
  have h := hi'.trans hj'.symm
  exact ⟨c.step i hi j hj (congrArg Prod.snd h),w.spread hi hj (congrArg Prod.fst h)⟩

def Large (N n : ℕ) := 10*N < n^2

theorem Window.rigid (w : Window S X Y M N A B D) (c : Chart S X M N)
    (ha : A ≠ 0) (hf : FewLabels N) (hl : Large N S.card) :
    M = 6 ∧ A.natAbs = 1 ∧ 4 ≤ (used S X M).card := by
  have he : 100*(used S X M).card^2 ≤ N :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left used_le 2)).trans (hf M c.pos c.size)
  by_contra! hh
  have hh' : M ≠ 6 ∨ A.natAbs ≠ 1 ∨ (used S X M).card < 4 := by tauto
  exact (not_lt_of_ge (subcritical
    (rate_loss c.pos (Int.natAbs_pos.mpr ha) used_le hh') he
    (width_le N (M*A.natAbs)) (w.count c ha))) hl

theorem empty_code (hu : 4 ≤ (used S X 6).card) :
    ∃ i ∈ S, ¬ (2:ℤ) ∣ X i ∧ ¬ (3:ℤ) ∣ X i := by
  have h6 : Nat.primeFactors 6 = {2,3} := by
    rw [show 6 = 2*3 by rfl,Nat.primeFactors_mul (by decide) (by decide),
      Nat.prime_two.primeFactors,Nat.prime_three.primeFactors]
    simp
  have he : used S X 6 = (Nat.primeFactors 6).powerset :=
    eq_of_subset_of_card_le used_sub (by rw [card_powerset,h6];norm_num;exact hu)
  have hh : ∅ ∈ used S X 6 := by rw [he];exact empty_mem_powerset _
  obtain ⟨i,hi,hi'⟩ := mem_image.mp hh
  refine ⟨i,hi,?_,?_⟩
  · intro h
    have hm : 2 ∈ code 6 (X i) := mem_filter.mpr ⟨by simp [h6],by simpa using h⟩
    exact notMem_empty _ (hi' ▸ hm)
  · intro h
    have hm : 3 ∈ code 6 (X i) := mem_filter.mpr ⟨by simp [h6],by simpa using h⟩
    exact notMem_empty _ (hi' ▸ hm)

end Directions.Grid
