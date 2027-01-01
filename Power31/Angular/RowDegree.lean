/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Angular.TwoCover
public import Power31.Angular.EntropyCharge

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Polar

open Real

variable {K H r m : ℝ} {M a n N : ℕ} {t : ℕ → ℕ} {w : ℕ → ℝ} {α : Type*}
  {X : Finset α} {z : ℕ → α}

/-- The reference mass is the mean number per row in a rank window. -/
def Proper (r H m : ℝ) : Prop := r/1000 ≤ m ∧ m ≤ H*r

def Balanced (X : Finset α) (z : ℕ → α) (a n : ℕ) (H : ℝ) :=
  (∑ x ∈ X, if Proper (n*(1/X.card:ℝ)) H (hits (face z x) a n) then
    (0:ℝ) else hits (face z x) a n) ≤ n/100

def densityCap (K : ℝ) := Real.exp (1000*(K+1))

theorem cap_one (hK : 0 ≤ K) : 1 ≤ densityCap K :=
  Real.one_le_exp_iff.mpr (by positivity)

theorem degree_tail (hK : 0 ≤ K) (hr : 0 < r) (hm : 0 ≤ m) :
    (if Proper r (densityCap K) m then 0 else m) ≤
      r/1000 + loss m r / (1000*(K+1/2)) := by
  have hx : 0 ≤ loss m r / (1000*(K+1/2)) :=
    div_nonneg (loss_nonneg hm hr) (by positivity)
  split
  · positivity
  next h =>
    unfold Proper at h
    by_cases hh : r/1000 ≤ m
    · have hu := lt_of_not_ge fun h' => h ⟨hh,h'⟩
      have hl : 1000*(K+1) < Real.log (m/r) :=
        Real.lt_log_iff_exp_lt (div_pos (lt_of_lt_of_le (by positivity) hh) hr) |>.mpr
          ((lt_div_iff₀ hr).mpr hu)
      have hq : m ≤ loss m r / (1000*(K+1/2)) := by
        rw [le_div_iff₀ (by positivity)]
        unfold loss
        linarith only [mul_le_mul_of_nonneg_left hl.le hm,hr,hm]
      linarith
    linarith

theorem Marks.balanced (hz : Marks M X z) (hv : a+n ≤ M) (hn : 0 < n) (hK : 0 ≤ K)
    (hc : potential X z a n ≤ K*n) : Balanced X z a n (densityCap K) := by
  have hp := hz.pos (by omega)
  have hr : (0:ℝ) < n*(1/X.card:ℝ) := by positivity
  unfold Balanced
  refine le_trans (sum_le_sum fun x _ => degree_tail hK hr (hits_nonneg (face z x) a n)) ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  have he : X.card * (n*(1/X.card:ℝ)/1000) = (n:ℝ)/1000 := by field_simp
  rw [he]
  have h' : ∑ x ∈ X, loss (hits (face z x) a n) (n*(1/X.card:ℝ))/(1000*(K+1/2)) =
      potential X z a n / (1000*(K+1/2)) := by
    simp only [div_eq_mul_inv,potential,cost,sum_mul]
  rw [h']
  have ht : potential X z a n / (1000*(K+1/2)) ≤ (n:ℝ)/1000 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [hc,Nat.cast_nonneg n (α:=ℝ)]
  linarith only [ht,Nat.cast_nonneg n (α:=ℝ)]

theorem RegularAt.balanced {u : ℕ} (hu : RegularAt M (toll N t w) K u) (hK : 0 ≤ K)
    (hz : Marks M X z) (h : Dominates M t w z) (ht : Monotone t)
    (hc : X.card ≤ N) (hv : a+n ≤ M) (hN : N ≤ n) (hi : u ∈ bar a n) :
    Balanced X z a n (densityCap K) := by
  have hn : 0 < n := by have := mem_bar.mp hi; omega
  apply hz.balanced hv hn hK
  have h₁ := hz.charge h ht (l:=0) (by simpa using hc) hv hn hN
  simp only [Nat.cast_zero,mul_zero,add_zero] at h₁
  exact h₁.trans (hu a n hv hi)

end Directions.BandGap.Lift.Polar
