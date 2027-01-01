/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.Algebraic.MixAlgBox

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! The logarithmic cost of algebraic digit columns. -/

namespace ComplexGap

namespace MixedMahler

open Wulff Real Polynomial
open scoped Topology Pointwise

variable {d r n k h c m : ℕ} {q : Fin (d+1) → ℂˣ} {S : Finset Chart}
  {A B W : Finset ℂ} {x u : ℂ} {P : ℤ[X]}

variable {J C K t : ℝ}

theorem log_digits (hp : P≠0) (hz : aeval u P=0) (hh : 2≤h) (hn : 1≤n) :
    log (digits h u n).card ≤ log 10 + P.natDegree*(log n+log h) + n*log (Two.M P) := by
  have hM := Two.M_one hp
  have hM' : 0<Two.M P := zero_lt_one.trans_le hM
  have hl : 1≤(n:ℝ) := by exact_mod_cast hn
  have hh' : 1≤(h:ℝ) := by exact_mod_cast (show 1≤h by omega)
  have h₁ := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hl hh') (n:=P.natDegree))
    (one_le_pow₀ hM (n:=n))
  have he : ((digits h u n).card:ℝ) ≤
      10*((n:ℝ)*h)^P.natDegree*(Two.M P)^n := by
    apply (digits_upper_mahler hp hz h n).trans
    unfold Two.M at *
    linarith only [h₁]
  apply (log_le_log (Nat.cast_pos.mpr (card_pos.mpr ⟨_,digit_zero hh u n⟩)) he).trans_eq
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_mul (by positivity) (by positivity)]

def overhead (r p : ℕ) (J : ℝ) := r*(log 10+2*p*log J)

def slope (d r p : ℕ) : ℝ := (d+3:ℝ)*r*p

theorem log_piece (hp : P≠0) (hz : aeval u P=0) (hh : 2≤h) (hn : 1≤n)
    (hJ : 1≤J) (ht : 1≤t) (hl : (n:ℝ)≤J*t^(d+1)) (hw : (h:ℝ)≤J*t^2) (r : ℕ) :
    (r:ℝ)*log (digits h u n).card ≤
      (overhead r P.natDegree J+slope d r P.natDegree*log t) +
      (r*log (Two.M P))*(n:ℝ) := by
  have ht' : 0<t := zero_lt_one.trans_le ht
  have hJ' : 0<J := zero_lt_one.trans_le hJ
  have h₀ := log_le_log (by positivity) hl
  have h₁ := log_le_log (by positivity) hw
  rw [log_mul hJ'.ne' (by positivity),log_pow] at h₀ h₁
  push_cast at h₀ h₁
  have h₂ := (log_digits hp hz hh hn).trans (add_le_add_left
    (add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add h₀ h₁)
      (Nat.cast_nonneg (α:=ℝ) P.natDegree)) _) _)
  apply (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α:=ℝ) r)).trans_eq
  unfold overhead slope
  ring

def G (r p : ℕ) (C J : ℝ) := log J+C*overhead r p J
def L (d r p : ℕ) (C : ℝ) := d+3+C*slope d r p

theorem G_nonneg (r p : ℕ) (hC : 0≤C) (hJ : 1≤J) : 0≤G r p C J := by
  have hj := log_nonneg hJ
  have hh := log_nonneg (by norm_num : (1:ℝ)≤10)
  unfold G overhead
  positivity

theorem L_ge (d r p : ℕ) (hC : 0≤C) : 1≤L d r p C := by
  have hs : 0≤C*slope d r p := by unfold slope;positivity
  unfold L
  linarith [Nat.cast_nonneg (α:=ℝ) d]

theorem log_box {ι : Type*} {E : Finset ι} {l : ι → ℕ}
    (hp : P≠0) (hz : aeval u P=0) (hh : 2≤h)
    (hJ : 1≤J) (ht : 1≤t) (hl : ∀ i∈E,1≤l i ∧ (l i:ℝ)≤J*t^(d+1))
    (hw : (h:ℝ)≤J*t^2) (he : (E.card:ℝ)≤C*t^d) (hs : ∑ i∈E,(l i:ℝ)≤K*t^(d+1))
    (hy : log B.card ≤ ∑ i∈E,(r:ℝ)*log (digits h u (l i)).card) :
    log B.card ≤ (C*t^d)*(overhead r P.natDegree J+slope d r P.natDegree*log t) +
      (r*log (Two.M P))*(K*t^(d+1)) := by
  apply (hy.trans (sum_le_sum (fun i hi =>
    log_piece hp hz hh (hl i hi).1 hJ ht (hl i hi).2 hw r))).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum]
  have hM := log_nonneg (Two.M_one hp)
  have h₀ := log_nonneg ht
  have h₁ := log_nonneg hJ
  have h₂ := log_nonneg (by norm_num : (1:ℝ)≤10)
  unfold overhead slope
  exact add_le_add (mul_le_mul_of_nonneg_right he (by positivity))
    (mul_le_mul_of_nonneg_left hs (by positivity))

theorem log_total (hJ : 1≤J) (ht : 1≤t) (hn : 1≤n) (hnt : (n:ℝ)≤t)
    (hk : 1≤k) (hkt : (k:ℝ)≤J*t^(d+1)) (hB : 0∈B)
    (hy : log B.card ≤ (C*t^d)*(overhead r P.natDegree J+slope d r P.natDegree*log t) +
      (r*log (Two.M P))*(K*t^(d+1))) :
    log (↑(k*B.card*n^2:ℕ):ℝ) ≤ MixedSharp.envelope d
      (r*log (Two.M P)*K) (G r P.natDegree C J) (L d r P.natDegree C) t := by
  have ht' : 0<t := zero_lt_one.trans_le ht
  have hj' : 0<J := zero_lt_one.trans_le hJ
  have hp : 0<B.card := card_pos.mpr ⟨_,hB⟩
  have he := log_le_log (by positivity) hkt
  rw [log_mul hj'.ne' (by positivity),log_pow] at he
  have h₀ := log_le_log (by positivity) hnt
  have h₁ := log_nonneg ht
  have h₂ := log_nonneg hJ
  have h₃ := le_mul_of_one_le_left
    (show 0≤log J+(↑(d+1:ℕ):ℝ)*log t+2*log t by positivity) (one_le_pow₀ ht (n:=d))
  push_cast at *
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),log_pow]
  push_cast
  calc
    _ ≤ t^d*(log J+(d+1:ℝ)*log t+2*log t) +
        ((C*t^d)*(overhead r P.natDegree J+slope d r P.natDegree*log t) +
          (r*log (Two.M P))*(K*t^(d+1))) := by linarith only [h₀,h₃,he,hy]
    _ = _ := by
      unfold MixedSharp.envelope G L
      rw [pow_succ]
      field_simp
      ring

end MixedMahler

end ComplexGap

end Directions.Critical
