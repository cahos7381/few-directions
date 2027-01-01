/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Angular.RankTests

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Polar

open Real

namespace Table
variable {T : Table} {a n b m l i j : ℕ} {H δ : ℝ}

/-- Retain rows of ordinary degree, small aggregate discrepancy,
and nonnegligible mass in the selected velocity bin. -/
def Ready (T : Table) (a n l : ℕ) (H : ℝ) (p : ℂ × ℕ) :=
  let d := T.rows.degree a n p.1
  Proper (n*(1/T.X.card:ℝ)) H d ∧ T.rows.defect a n p.1 ≤ 100*T.E a n*d ∧
    d ≤ 100 * 2^l * T.rows.load a n l p.1 p.2

def lit (T : Table) (a n l : ℕ) (H : ℝ) (i : ℕ) :=
  T.Ready a n l H (T.rows.key l i)

theorem Sample.defects (h : T.Sample a n H) :
    ∑ x ∈ T.X, T.rows.defect a n x ≤ n*T.E a n := by
  change ∑ x ∈ T.rows.X, T.rows.defect a n x ≤ n*T.E a n
  rw [T.rows.defect_sum a n h.pos]
  exact mul_le_mul_of_nonneg_left (T.row_E a n) (Nat.cast_nonneg _)

theorem Sample.defect_avg (h : T.Sample a n H) :
    ∑ x ∈ T.X, T.rows.defect a n x / (100*T.E a n) ≤ (n:ℝ)/100 := by
  rw [sum_div_const]
  rcases (T.E_nonneg a n).eq_or_lt with he|he
  · rw [←he,mul_zero,div_zero]
    positivity
  rw [div_le_iff₀ (by positivity)]
  linarith only [h.defects]

theorem Sample.defect_markov (h : T.Sample a n H) {x : ℂ} (hx : x ∈ T.X)
    (he : ¬T.rows.defect a n x ≤ 100*T.E a n*T.rows.degree a n x) :
    T.rows.degree a n x ≤ T.rows.defect a n x / (100*T.E a n) := by
  rcases (T.E_nonneg a n).eq_or_lt with hh|hh
  · have hu := (single_le_sum (f:=T.rows.defect a n)
      (fun _ _ => T.rows.defect_nonneg ..) hx).trans h.defects
    rw [←hh,mul_zero] at hu
    rw [←hh,mul_zero,zero_mul] at he
    exact False.elim (he hu)
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact (not_le.mp he).le

def denied (T : Table) (a n l : ℕ) (H : ℝ) (p : ℂ × ℕ) := ¬T.Ready a n l H p

theorem Sample.reject_row (h : T.Sample a n H) (l : ℕ) {x : ℂ} (hx : x ∈ T.X) :
    (∑ b ∈ range (2^l), if T.denied a n l H (x,b) then T.rows.load a n l x b else 0) ≤
      (if Proper (n*(1/T.X.card:ℝ)) H (T.rows.degree a n x) then 0 else T.rows.degree a n x) +
        T.rows.defect a n x / (100*T.E a n) + T.rows.degree a n x / 100 := by
  let R := T.rows
  let d := R.degree a n x
  have hd : 0 ≤ d := hits_nonneg ..
  have hu : 0 ≤ T.rows.defect a n x / (100*T.E a n) :=
    div_nonneg (T.rows.defect_nonneg ..) (mul_nonneg (by norm_num) (T.E_nonneg ..))
  have hv : (∑ b ∈ range (2^l), if T.denied a n l H (x,b) then R.load a n l x b else 0) ≤ d := by
    unfold d
    rw [←R.loads a n l x]
    apply sum_le_sum
    intro b _
    split
    · exact le_rfl
    exact hits_nonneg ..
  change _ ≤ (if Proper _ H d then 0 else d) + _ + d / 100
  split
  next hp =>
    by_cases he : R.defect a n x ≤ 100*T.E a n*d
    · have hw : (∑ b ∈ range (2^l), if T.denied a n l H (x,b) then R.load a n l x b else 0)
          ≤ ∑ _b ∈ range (2^l), d/(100*2^l) := by
        apply sum_le_sum
        intro b _
        split
        next hn =>
          have hf : ¬d ≤ 100*2^l*R.load a n l x b := fun hb => hn ⟨hp,he,hb⟩
          rw [le_div_iff₀ (by positivity),mul_comm]
          exact (not_le.mp hf).le
        positivity
      rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,
        show (2:ℝ)^l * (d/(100*2^l)) = d/100 by field_simp] at hw
      exact hw.trans (le_add_of_nonneg_left (add_nonneg le_rfl hu))
    rw [zero_add]
    exact hv.trans ((h.defect_markov hx he).trans (le_add_of_nonneg_right (by positivity)))
  exact hv.trans ((le_add_of_nonneg_right hu).trans (le_add_of_nonneg_right (by positivity)))

theorem Sample.reject (h : T.Sample a n H) (l : ℕ) :
    T.rows.count l (T.denied a n l H) a n ≤ (3/100:ℝ)*n := by
  rw [Side.count_expansion]
  refine le_trans (sum_le_sum fun x hx => h.reject_row l hx) ?_
  rw [sum_add_distrib,sum_add_distrib,sum_div_const T.rows.X (T.rows.degree a n) 100,T.rows.degree_sum]
  have hd : (∑ x ∈ T.X, if Proper (n*(1/T.X.card:ℝ)) H (T.rows.degree a n x) then
    0 else T.rows.degree a n x) ≤ n/100 := h.balanced
  have he : T.rows.X = T.X := rfl
  rw [he]
  linarith only [hd,h.defect_avg]

end Table

end Directions.BandGap.Lift.Polar
