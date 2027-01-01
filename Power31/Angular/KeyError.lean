/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Angular.SampleCost

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Polar

open Real

variable {a n l i : ℕ} {α : Type*}

/-- Reassemble marked edge counts within an arbitrary rank interval. -/
theorem hits_sum (Z : Finset α) (z : ℕ → α) (P : α → Prop)
    (hz : ∀ i, z i ∈ Z) (a n : ℕ) :
    hits (fun i => P (z i)) a n =
      ∑ x ∈ Z.filter P, hits (face z x) a n := by
  have h := sum_fiberwise_eq_sum_filter (bar a n) (Z.filter P) z (fun _ => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one,mem_filter,hz,true_and] at h
  simpa only [hits,filter_face] using h.symm

theorem hits_imp {P Q : ℕ → Prop} (h : ∀ i ∈ bar a n, P i → Q i) :
    hits P a n ≤ hits Q a n := by
  apply Nat.cast_le.mpr
  apply card_le_card
  intro i hi
  obtain ⟨hi,hp⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hi,h _ hi hp⟩

theorem hits_congr {P Q : ℕ → Prop} (h : ∀ i ∈ bar a n, P i ↔ Q i) :
    hits P a n = hits Q a n :=
  le_antisymm (hits_imp fun i hi => (h i hi).mp) (hits_imp fun i hi => (h i hi).mpr)

theorem hits_as_sum (P : ℕ → Prop) (a n : ℕ) :
    hits P a n = ∑ i ∈ bar a n, if P i then (1:ℝ) else 0 := by
  rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one,hits]

theorem hits_not (P : ℕ → Prop) (a n : ℕ) :
    hits P a n + hits (fun i => ¬P i) a n = n := by
  rw [hits_as_sum,hits_as_sum,←sum_add_distrib]
  have h : ∑ _i ∈ bar a n, (1:ℝ) = n := by simp
  refine Eq.trans ?_ h
  apply sum_congr rfl
  intro i _
  by_cases hi : P i <;> simp [hi]

theorem hits_and {P Q : ℕ → Prop} (a n : ℕ) :
    hits (fun i => P i ∧ Q i) a n + hits (fun i => P i ∧ ¬Q i) a n = hits P a n := by
  simp only [hits_as_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases hi : Q i <;> simp [hi]

namespace Side

variable (R : Side) {x : ℂ} {b : ℕ}

def flag (l : ℕ) (x : ℂ) (b : ℕ) := face (R.key l) (x,b)

def degree (a n : ℕ) (x : ℂ) := hits (face R.x x) a n

def load (a n l : ℕ) (x : ℂ) (b : ℕ) := hits (R.flag l x b) a n

def damage (a n l : ℕ) (x : ℂ) :=
  ∑ b ∈ range (2^l), error (R.flag l x b) a n

def defect (a n : ℕ) (x : ℂ) := ∑' l, discount l * R.damage a n l x

theorem flag_iff (l : ℕ) (x : ℂ) (b i : ℕ) :
    R.flag l x b i ↔ R.x i = x ∧ bin l (R.v i) = b := by
  simp [flag,face,key]

theorem flag_zero (x : ℂ) : R.flag 0 x 0 = face R.x x := by
  funext i
  simp only [R.flag_iff,bin_zero (R.bounded i).1 (R.bounded i).2,and_true,face]

theorem degree_sum (a n : ℕ) : ∑ x ∈ R.X, R.degree a n x = (n:ℝ) :=
  Marks.total (M:=a+n) (z:=R.x) (Z:=R.X) (fun _ _ => R.mem _) le_rfl

theorem loads (a n l : ℕ) (x : ℂ) :
    ∑ b ∈ range (2^l), R.load a n l x b = R.degree a n x := by
  have h := sum_fiberwise_eq_sum_filter ((bar a n).filter (face R.x x)) (range (2^l))
    (fun i => bin l (R.v i)) (fun _ => (1:ℝ))
  have hm : ∀ i, bin l (R.v i) ∈ range (2^l) := fun i => (mem_product.mp (R.key_mem l i)).2
  simp only [hm,and_true,sum_const,nsmul_eq_mul,mul_one,filter_filter] at h
  have he : ∀ b, R.flag l x b = (fun i => face R.x x i ∧ bin l (R.v i) = b) := by
    intro b
    funext i
    exact propext (R.flag_iff ..)
  simpa only [degree,load,hits,he] using h

theorem damage_nonneg (a n l : ℕ) (x : ℂ) : 0 ≤ R.damage a n l x :=
  sum_nonneg fun _ _ => error_nonneg ..

theorem damage_le (a n l : ℕ) (x : ℂ) : R.damage a n l x ≤ R.degree a n x := by
  rw [←R.loads a n l x]
  exact sum_le_sum fun _ _ => error_upper ..

theorem damage_sum (a n l : ℕ) (hn : 0 < n) :
    ∑ x ∈ R.X, R.damage a n l x = (n:ℝ)*R.errAt l a n := by
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr hn
  rw [errAt,err,mul_div_cancel₀ _ hp.ne',keys,sum_product]
  rfl

theorem defect_summable (a n : ℕ) (x : ℂ) :
    Summable fun l => discount l * R.damage a n l x :=
  disc_summable (fun _ => R.damage_nonneg ..) (fun _ => R.damage_le ..)

theorem defect_nonneg (a n : ℕ) (x : ℂ) : 0 ≤ R.defect a n x :=
  tsum_nonneg fun _ => mul_nonneg (disc_pos _).le (R.damage_nonneg ..)

theorem defect_sum (a n : ℕ) (hn : 0 < n) :
    ∑ x ∈ R.X, R.defect a n x = (n:ℝ)*R.discrepancy a n := by
  unfold defect discrepancy mix
  rw [←Summable.tsum_finsetSum (fun x (_ : x ∈ R.X) => R.defect_summable a n x),←tsum_mul_left]
  apply tsum_congr
  intro l
  rw [←mul_sum,R.damage_sum a n l hn]
  ring

theorem error_le_defect (a n l : ℕ) (x : ℂ) (hb : b ∈ range (2^l)) :
    discount l * error (R.flag l x b) a n ≤ R.defect a n x := by
  have h := (R.defect_summable a n x).le_tsum l (fun _ _ =>
    mul_nonneg (disc_pos _).le (R.damage_nonneg ..))
  refine le_trans ?_ h
  exact mul_le_mul_of_nonneg_left (single_le_sum
    (f:=fun b => error (R.flag l x b) a n) (fun _ _ => error_nonneg ..) hb) (disc_pos l).le

end Side

end Directions.BandGap.Lift.Polar
