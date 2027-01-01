/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Angular.EntropyRanks

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Polar

open Real

variable {M a n R l : ℕ} {t : ℕ → ℕ} {w : ℕ → ℝ} {α : Type*}
  {s : Finset ℕ} {Z : Finset α} {z : ℕ → α}

/-- A row weight may overcount a fiber. The same weight can therefore
also be used after refining the marks on the opposite side. -/
def Dominates (M : ℕ) (t : ℕ → ℕ) (w : ℕ → ℝ) (z : ℕ → α) : Prop :=
  ∀ i ∈ range M, (((range M).filter fun j => z j = z i ∧ t j = t i).card : ℝ) ≤ w i

theorem Dominates.one (h : Dominates M t w z) {i : ℕ} (hi : i ∈ range M) : 1 ≤ w i := by
  apply le_trans _ (h i hi)
  have hh : 0 < ((range M).filter fun j => z j = z i ∧ t j = t i).card :=
    card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,rfl,rfl⟩⟩
  exact_mod_cast (show 1 ≤ _ from hh)

theorem Dominates.refine {β : Type*} (h : Dominates M t w z) {y : ℕ → β}
    (hy : ∀ i ∈ range M, ∀ j ∈ range M, y j = y i → z j = z i) :
    Dominates M t w y := by
  intro i hi
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (h i hi)
  intro j hj
  obtain ⟨hj,he,ht⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨hj,hy i hi j hj he,ht⟩

theorem reciprocal_sum (s : Finset ℕ) (hw : ∀ i ∈ s, (s.card : ℝ) ≤ w i) :
    ∑ i ∈ s, 1 / w i ≤ (1:ℝ) := by
  rcases s.eq_empty_or_nonempty with he|he
  · simp [he]
  have hp : (0:ℝ) < s.card := by exact_mod_cast card_pos.mpr he
  calc
    _ ≤ ∑ _i ∈ s, 1 / (s.card : ℝ) :=
      sum_le_sum fun i hi => one_div_le_one_div_of_le hp (hw i hi)
    _ = 1 := by rw [sum_const,nsmul_eq_mul,mul_div_cancel₀ _ hp.ne']

theorem Dominates.sum (h : Dominates M t w z) (ht : Monotone t)
    (hv : a+n ≤ M) (x : α) :
    ∑ i ∈ (bar a n).filter (fun i => z i = x), 1 / w i ≤ (span t a n : ℝ) := by
  let s := (bar a n).filter fun i => z i = x
  have hh : ∀ i ∈ s, t i ∈ bar (t a) (span t a n) :=
    fun _ hi => span_range ht (mem_filter.mp hi).1
  rw [←sum_fiberwise_of_maps_to hh]
  calc
    _ ≤ ∑ _j ∈ bar (t a) (span t a n), (1:ℝ) := by
      apply sum_le_sum
      intro j _
      apply reciprocal_sum
      intro i hi
      obtain ⟨hi,ht⟩ := mem_filter.mp hi
      obtain ⟨hi,hz⟩ := mem_filter.mp hi
      refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (h i (bar_sub hv hi))
      intro u hu
      obtain ⟨hu,he⟩ := mem_filter.mp hu
      obtain ⟨hu,hh⟩ := mem_filter.mp hu
      exact mem_filter.mpr ⟨bar_sub hv hu,hh.trans hz.symm,he.trans ht.symm⟩
    _ = _ := by simp

/-- Jensen's inequality in the form needed for a terminal node. -/
theorem log_sum {d : ℝ} (hd : 0 < d) (hw : ∀ i ∈ s, 0 < w i)
    (hs : ∑ i ∈ s, 1 / w i ≤ d) :
    s.card * Real.log (s.card / d) ≤ ∑ i ∈ s, Real.log (w i) := by
  rcases s.eq_empty_or_nonempty with he|he
  · simp [he]
  have hp : (0:ℝ) < s.card := by exact_mod_cast card_pos.mpr he
  have h : ∑ i ∈ s, (Real.log (s.card / d) - Real.log (w i)) ≤
      ∑ i ∈ s, ((s.card/d) * (1/w i) - 1) := by
    apply sum_le_sum
    intro i hi
    rw [←Real.log_div (div_pos hp hd).ne' (hw i hi).ne',←mul_div_assoc,mul_one]
    exact Real.log_le_sub_one_of_pos (div_pos (div_pos hp hd) (hw i hi))
  rw [sum_sub_distrib,sum_sub_distrib,←mul_sum,sum_const,sum_const,nsmul_eq_mul,
    nsmul_eq_mul,mul_one] at h
  have hu := mul_le_mul_of_nonneg_left hs (div_pos hp hd).le
  rw [div_mul_cancel₀ _ hd.ne'] at hu
  linarith only [hu,h]

def face (z : ℕ → α) (x : α) (i : ℕ) : Prop := z i = x

theorem Dominates.cell (h : Dominates M t w z) (ht : Monotone t)
    (hv : a+n ≤ M) (x : α) :
    hits (face z x) a n * Real.log (hits (face z x) a n / span t a n) ≤
      ∑ i ∈ (bar a n).filter (fun i => z i = x), Real.log (w i) := by
  apply log_sum (by exact_mod_cast span_pos t a n) _ (h.sum ht hv x)
  intro i hi
  exact zero_lt_one.trans_le (h.one (bar_sub hv (mem_filter.mp hi).1))

end Directions.BandGap.Lift.Polar
