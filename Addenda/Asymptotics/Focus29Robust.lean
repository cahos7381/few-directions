module

public import Addenda.Asymptotics.Focus29Steady

/-!
# An invariant bound for cancellation

The right scale for a relation is the sum of the magnitudes of its
own terms. Terms with coefficient zero cost nothing. A large new
entry can be prepended without changing an existing loss of at least two.
-/

@[expose] public section
noncomputable section

open Finset Directions.Grid Directions.Wiring Directions.Wiring.Sectors

namespace Directions.BandGap.Escape28.Clock.Focus

open scoped Classical

open Steps Burst

variable {S U V : Finset ℝ} {μ d e a b : ℝ} {s : ℝ → ℝ}
    {H W C A L R M K i j : ℕ}


variable {r J : ℕ} {x : Fin r → ℝ}

def Robust (x : Fin r → ℝ) (L K : ℕ) : Prop :=
  ∀ m : Fin r → ℤ, (∀ i, |m i| ≤ (L:ℤ)) →
    ∑ i, |(m i:ℝ)*x i| ≤ (K:ℝ)*|∑ i, (m i:ℝ)*x i|

theorem Robust.scale_iff (hm : 0 < μ) :
    Robust (fun i => μ*x i) L K ↔ Robust x L K := by
  have h (m : Fin r → ℤ) : (∑ i, |(m i:ℝ)*(μ*x i)| ≤ (K:ℝ)*|∑ i, (m i:ℝ)*(μ*x i)|) ↔
      (∑ i, |(m i:ℝ)*x i| ≤ (K:ℝ)*|∑ i, (m i:ℝ)*x i|) := by
    simp_rw [mul_left_comm (↑(m _) : ℝ) μ,abs_mul μ,abs_of_pos hm]
    rw [← mul_sum,← mul_sum,abs_mul,abs_of_pos hm,mul_left_comm (K:ℝ),
      mul_le_mul_iff_right₀ hm]
  exact ⟨fun hh m h' => (h m).mp (hh m h'),fun hh m h' => (h m).mpr (hh m h')⟩

theorem bound_terms (m : Fin r → ℤ) (hl : ∀ i, |m i| ≤ (L:ℤ))
    (hh : ∀ i, |x i| ≤ C) :
    ∑ i, |(m i:ℝ)*x i| ≤ (r:ℝ)*L*C := by
  apply (sum_le_sum (s:=univ) (g:=fun _ => (L:ℝ)*C) (fun i _ => ?_)).trans
  · simp [mul_assoc]
  rw [abs_mul]
  exact mul_le_mul (by exact_mod_cast hl i) (hh i) (abs_nonneg _) (Nat.cast_nonneg _)

theorem from_free (h : Free x L K) (hh : ∀ i, |x i| ≤ C) (hj : r*L*C*K ≤ J) :
    Robust x L J := by
  intro m hm
  by_cases he : ∃ i, m i ≠ 0
  · apply (bound_terms m hm hh).trans
    have h₁ := mul_le_mul_of_nonneg_left (h m hm he) (show 0 ≤ (r:ℝ)*L*C by positivity)
    rw [mul_one,← mul_assoc] at h₁
    exact h₁.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (abs_nonneg _))
  push Not at he
  simp [he]

def factor (r L : ℕ) := 3*r*L+1

theorem Robust.enlarge (h : Robust x L K) (hh : ∀ i, |x i| ≤ 1)
    (hK : K ≤ J) (hJ : 2 ≤ J) (ht : (factor r L:ℝ) < μ) :
    Robust (Fin.cons μ x) L J := by
  intro m hm
  let z := fun i : Fin r => m i.succ
  have hz : ∀ i, |z i| ≤ (L:ℤ) := fun i => hm i.succ
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ]
  by_cases h₀ : m 0 = 0
  · rw [h₀,Int.cast_zero,zero_mul,abs_zero,zero_add,zero_add]
    exact (h z hz).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hK) (abs_nonneg _))
  have hu := bound_terms (C:=1) z hz (by simpa only [Nat.cast_one] using hh)
  rw [Nat.cast_one,mul_one] at hu
  have h₁ : 1 ≤ |(m 0:ℝ)| := by exact_mod_cast Int.one_le_abs h₀
  have ht' : 0 < μ := lt_of_le_of_lt (Nat.cast_nonneg _) ht
  have hh' : μ ≤ |(m 0:ℝ)*μ| := by
    rw [abs_mul,abs_of_pos ht']
    exact le_mul_of_one_le_left ht'.le h₁
  let y := ∑ i, (z i:ℝ)*x i
  have hy : |y| ≤ (r:ℝ)*L := (abs_sum_le_sum_abs _ _).trans hu
  have hf := abs_sub_abs_le_abs_sub ((m 0:ℝ)*μ) (-y)
  rw [abs_neg,sub_neg_eq_add] at hf
  have hk := mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ J by exact_mod_cast hJ)
    (abs_nonneg ((m 0:ℝ)*μ+y))
  unfold factor at ht
  push_cast at ht
  change |(m 0:ℝ)*μ|+∑ i, |(z i:ℝ)*x i| ≤ (J:ℝ)*|(m 0:ℝ)*μ+y|
  linarith only [hu,hy,ht,hh',hf,hk]

end Directions.BandGap.Escape28.Clock.Focus
