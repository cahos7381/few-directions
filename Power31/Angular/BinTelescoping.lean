/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Angular.BinRep

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Polar

open Real

namespace Side

def centered (a n : ℕ) (F : ℝ → ℕ → ℝ) (v : ℝ) (j : ℕ) := F v j - mean a n (F v)

def trial (R : Side) (a n l : ℕ) (F : ℝ → ℕ → ℝ) (i : ℕ) :=
  centered a n F (R.v (R.rep a n l i)) i

def trialSum (R : Side) (a n l : ℕ) (x : ℂ) (b : ℕ) (F : ℝ → ℕ → ℝ) (m : ℕ) :=
  ∑ i ∈ R.classOf a n l x b, R.trial a n m F i

/-- Local hypotheses tested against signed rank laws on fixed bins. -/
structure Test (R : Side) (a n l : ℕ) (x : ℂ) (b : ℕ) (F : ℝ → ℕ → ℝ) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  base : ∀ i ∈ R.classOf a n l x b,
    |signed a n (R.flag l x b) (F (R.v i))| ≤
      C * discount l * error (R.flag l x b) a n
  change : ∀ m, l ≤ m → ∀ i ∈ R.classOf a n l x b, ∀ j ∈ R.classOf a n l x b,
    |R.v i - R.v j| ≤ discount m → ∀ c : ℕ,
      |signed a n (R.flag (m+1) x c) (fun k => F (R.v i) k - F (R.v j) k)| ≤
        C * discount (m+1) * error (R.flag (m+1) x c) a n

variable {R : Side} {a n l m b c : ℕ} {x : ℂ} {F : ℝ → ℕ → ℝ} {C : ℝ}

theorem Test.start (h : R.Test a n l x b F C) (hb : b ∈ range (2^l)) :
    |R.trialSum a n l x b F l| ≤ C * (discount l * R.damage a n l x) := by
  rcases (R.classOf a n l x b).eq_empty_or_nonempty with he|⟨i,hi⟩
  · rw [trialSum,he,sum_empty,abs_zero]
    exact mul_nonneg h.nonneg (mul_nonneg (disc_pos _).le (R.damage_nonneg ..))
  have he : R.trialSum a n l x b F l =
      signed a n (R.flag l x b) (F (R.v (R.rep a n l i))) := by
    apply sum_congr rfl
    intro j hj
    rw [trial,rep_equal hi hj le_rfl]
    rfl
  rw [he,←mul_assoc]
  refine (h.base _ (rep_class hi le_rfl)).trans ?_
  exact mul_le_mul_of_nonneg_left (single_le_sum
    (f:=fun c => error (R.flag l x c) a n) (fun _ _ => error_nonneg ..) hb)
    (mul_nonneg h.nonneg (disc_pos _).le)

theorem Test.finer (h : R.Test a n l x b F C) (hm : l ≤ m) (c : ℕ) :
    |∑ i ∈ (R.classOf a n l x b).filter (fun i => bin (m+1) (R.v i) = c),
      (R.trial a n (m+1) F i - R.trial a n m F i)| ≤
        C * discount (m+1) * error (R.flag (m+1) x c) a n := by
  rcases ((R.classOf a n l x b).filter (fun i => bin (m+1) (R.v i) = c)).eq_empty_or_nonempty
    with he|⟨i,hi⟩
  · rw [he,sum_empty,abs_zero]
    exact mul_nonneg (mul_nonneg h.nonneg (disc_pos _).le) (error_nonneg ..)
  obtain ⟨hi,hh⟩ := mem_filter.mp hi
  have hi' : i ∈ R.classOf a n (m+1) x c := by
    obtain ⟨ha,hx,_⟩ := mem_class.mp hi
    exact mem_class.mpr ⟨ha,hx,hh⟩
  have hm' := hm.trans (Nat.le_succ m)
  rw [filter_eq hi hm' hh]
  refine le_trans (le_of_eq ?_) (h.change m hm _ (rep_class hi hm') _ (rep_class hi hm)
    (R.rep_close m (mem_class.mp hi).1) c)
  apply congrArg (fun z : ℝ => |z|)
  unfold signed
  apply sum_congr rfl
  intro j hj
  rw [trial,trial,rep_equal hi' hj le_rfl,rep_equal hi' hj (Nat.le_succ m),mean_sub]
  unfold centered
  ring

theorem Test.step (h : R.Test a n l x b F C) (hm : l ≤ m) :
    |R.trialSum a n l x b F (m+1) - R.trialSum a n l x b F m| ≤
      C * (discount (m+1) * R.damage a n (m+1) x) := by
  have hh : ∀ i ∈ R.classOf a n l x b, bin (m+1) (R.v i) ∈ range (2^(m+1)) :=
    fun i _ => (mem_product.mp (R.key_mem (m+1) i)).2
  rw [trialSum,trialSum,←sum_sub_distrib,←sum_fiberwise_of_maps_to hh,
    ←mul_assoc,damage,mul_sum]
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun c _ => h.finer hm c)

theorem Test.budget (h : R.Test a n l x b F C) (hb : b ∈ range (2^l)) (hm : l ≤ m) :
    |R.trialSum a n l x b F m| ≤
      C * (∑ r ∈ range (m+1), discount r * R.damage a n r x) := by
  induction m,hm using Nat.le_induction with
  | base =>
    refine (h.start hb).trans (mul_le_mul_of_nonneg_left ?_ h.nonneg)
    exact single_le_sum (f:=fun r => discount r * R.damage a n r x)
      (fun _ _ => mul_nonneg (disc_pos _).le (R.damage_nonneg ..))
      (mem_range.mpr (Nat.lt_succ_self _))
  | succ m hm ih =>
    rw [sum_range_succ _ (m+1),mul_add]
    have ha := abs_le.mp (h.step hm)
    have hi := abs_le.mp ih
    rw [abs_le]
    constructor <;> linarith only [ha,hi]

theorem Test.bound (h : R.Test a n l x b F C) (hb : b ∈ range (2^l)) :
    |∑ i ∈ R.classOf a n l x b, (F (R.v i) i - mean a n (F (R.v i)))| ≤
      C * R.defect a n x := by
  obtain ⟨m,hm,he⟩ := ((eventually_ge_atTop l).and (R.rep_final a n)).exists
  have hh : R.trialSum a n l x b F m =
      ∑ i ∈ R.classOf a n l x b, (F (R.v i) i - mean a n (F (R.v i))) := by
    apply sum_congr rfl
    intro i hi
    rw [trial,he _ (mem_class.mp hi).1]
    rfl
  rw [←hh]
  exact (h.budget hb hm).trans (mul_le_mul_of_nonneg_left
    ((R.defect_summable a n x).sum_le_tsum _ (fun _ _ =>
      mul_nonneg (disc_pos _).le (R.damage_nonneg ..))) h.nonneg)

end Side

end Directions.BandGap.Lift.Polar
