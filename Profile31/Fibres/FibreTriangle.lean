/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Fibres.FibreRows

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Fibres

/-! The two sides of the central row give a triangular sequence of overlaps. -/

open Real

theorem distance_sum (n : ℕ) :
    (∑ i∈range (2*n+1), (distance n i:ℝ)) = (n:ℝ)*(n+1) := by
  induction n with
  | zero => simp [distance]
  | succ n ih =>
    rw [show 2*(n+1)+1=2*n+1+1+1 by omega,sum_range_succ,sum_range_succ']
    have he (i : ℕ) : distance (n+1) (i+1) = distance n i := by unfold distance;omega
    simp only [he,ih,show distance (n+1) 0=n+1 by unfold distance;omega,
      show distance n (2*n+1)=n+1 by unfold distance;omega]
    push_cast
    ring

theorem triangle_bound {A : Finset ℂ} {f : ℂ → ℂ} {q : ℂ} {e n p : ℕ}
    (h : Near A e f) (hq : q≠0) (hf : ∀ x y, f (x+y)=f x+q*y)
    (ht : Step A p 1) (hp : 0<p) (hk : p≤A.card) (hs : FreeTo q (2*n+1)) :
    let k := (A.card:ℝ)
    let L := log (k/p)
    (2*(n:ℝ)+1)*k*L - (n:ℝ)*(n+1)*e*(L+1) ≤ k * log k := by
  have hb := sum_le_sum (s:=range (2*n+1)) fun j _ => row_entropy h hq hf ht hp hk n j
  have he := hb.trans (flag_count hs (row A f n))
  have hm : (row A f n).card = A.card := card_image_of_injective _ (h.1.iterate n)
  rw [hm,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,←sum_mul,←sum_mul,distance_sum] at he
  push_cast at he
  dsimp only
  convert he using 1
  ring

theorem triangular_cost {k e : ℝ} (hk : 0<k) (he : 0<e) (L : ℝ) (hL : 0≤L)
    {n : ℕ} (h₀ : (n:ℝ)≤k/e) (h₁ : k/e≤n+1)
    (hb : (2*(n:ℝ)+1)*k*L-(n:ℝ)*(n+1)*e*(L+1) ≤ k*log k) :
    (k/e) * (L-1) ≤ 1+log k := by
  have hu : k*(k/e) ≤ (2*(n:ℝ)+1)*k - (n:ℝ)*(n+1)*e := by
    rw [←mul_div_assoc,div_le_iff₀ he]
    rw [le_div_iff₀ he] at h₀
    rw [div_le_iff₀ he] at h₁
    nlinarith only [mul_nonneg (sub_nonneg.mpr h₀) (sub_nonneg.mpr h₁)]
  have hv : (n:ℝ)*(n+1)*e ≤ k*(k/e+1) := by
    rw [mul_right_comm]
    exact mul_le_mul ((le_div_iff₀ he).mp h₀) (by linarith) (by positivity) hk.le
  apply le_of_mul_le_mul_left _ hk
  linarith only [hb,mul_le_mul_of_nonneg_right hu hL,hv]

end Fibres

end ComplexGap

end Directions.Critical
