/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Multiplicative.CGWulffFinite

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Scale selection using a regular upper envelope. No growth assumption on the actual monomials is needed. -/

namespace ComplexGap

namespace Wulff

open scoped Topology

open Real

variable {d r K b n k : ℕ} {a B x : ℝ}

def major (d : ℕ) (a b K x : ℝ) :=
  x^d + (d+2+a*(x+b)^d)*log (K*(x+b))

def normMajor (d : ℕ) (a b K x : ℝ) :=
  (1+1/x)^d/log x + ((d+2)*(1/x)^d+a*(1+(b+1)/x)^d)*
    (1+log (K*(b+2))/log x)

theorem major_lower (d : ℕ) (ha : 0≤a) (hb : 0≤B) {K : ℝ} (hK : 1≤K) (hx : 1≤x) :
    x^d ≤ major d a B K x := by
  have hh := log_nonneg
    (one_le_mul_of_one_le_of_one_le hK (show 1≤x+B by linarith))
  exact le_add_of_nonneg_right (by positivity)

theorem cap_major (d r b : ℕ) (hK : 1≤K) (hn : 1≤n) :
    log (cap d r b K n) ≤ major d (r/(d.factorial:ℝ)) b K n := by
  have hf : 0<(d.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hc : ((n+b).choose d:ℝ) ≤ ((n:ℝ)+b)^d/d.factorial := by
    rw [le_div_iff₀ hf,mul_comm]
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose (n+b) d) ▸
      Nat.descFactorial_le_pow (n+b) d
  have hh := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α:=ℝ) r)
  have hk : 1≤(K:ℝ)*((n:ℝ)+b) := by
    exact_mod_cast Nat.mul_pos hK (show 0<n+b by omega)
  rw [cap,Nat.cast_pow,log_pow]
  push_cast
  apply le_trans _ (le_add_of_nonneg_left (by positivity : 0≤(n:ℝ)^d))
  apply mul_le_mul_of_nonneg_right _ (log_nonneg hk)
  simp only [div_eq_mul_inv] at hh ⊢
  linarith only [hh]

theorem major_fit (hk : 1≤k) (hn : 1≤n) (hK : 1≤K)
    (h : major d (r/(d.factorial:ℝ)) b K n≤log k) :
    cap d r b K n ≤ k := by
  have hp : 0<cap d r b K n := by unfold cap;positivity
  have hh := (cap_major d r b hK hn).trans h
  exact_mod_cast (log_le_log_iff (by positivity) (by positivity)).mp hh

theorem major_next (d : ℕ) (ha : 0≤a) (hb : 0≤B) {K : ℝ} (hK : 1≤K) (hx : 1<x) :
    major d a B K (x+1) ≤ x^d*log x*normMajor d a B K x := by
  have hp : 0<x := by linarith
  have hl := log_pos hx
  have hh : log (K*(x+1+B)) ≤ log x+log (K*(B+2)) := by
    rw [←log_mul hp.ne' (by positivity)]
    apply log_le_log (by positivity)
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  have h₁ : 1+1/x=(x+1)/x := by field_simp
  have h₂ : 1+(B+1)/x=(x+1+B)/x := by field_simp;ring
  have h₃ : 1+log (K*(B+2))/log x=(log x+log (K*(B+2)))/log x := by field_simp
  unfold major normMajor
  apply le_trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hh (by positivity : 0≤d+2+a*(x+1+B)^d)))
  rw [h₁,h₂,h₃,div_pow,div_pow,div_pow,one_pow]
  exact le_of_eq (by field_simp)

theorem sandwich {f : ℕ → ℝ} (hf : ∀ n : ℕ,1≤n → (n:ℝ)≤f n)
    {N : ℕ} (hn : 1≤N) {L : ℝ} (hl : f N≤L) :
    ∃ n≥N, f n≤L ∧ L<f (n+1) := by
  have hh : ∃ n : ℕ,N≤n ∧ L<f (n+1) := by
    obtain ⟨m,hm⟩ := exists_nat_gt L
    refine ⟨N+m,by omega,hm.trans_le ?_⟩
    exact le_trans (by exact_mod_cast (show m≤N+m+1 by omega)) (hf (N+m+1) (by omega))
  let n := Nat.find hh
  obtain ⟨hN,hL⟩ := Nat.find_spec hh
  change N≤n at hN
  refine ⟨n,hN,?_,hL⟩
  by_cases h : n=N
  · rwa [h]
  by_contra! ht
  exact Nat.find_min hh (show n-1<n by omega)
    ⟨by omega,by rwa [Nat.sub_add_cancel (show 1≤n by omega)]⟩

end Wulff

end ComplexGap

end Directions.Critical
