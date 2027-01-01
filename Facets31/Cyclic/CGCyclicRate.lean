/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Cyclic.CGCyclicFinite
public import Profile31.Upper.CGTwoMahler
public import Profile31.Upper.CGTwoUniversal

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Scale selection for the cyclic case. The number of initial levels affects only the rounding term. -/

namespace ComplexGap

namespace Cyclic

open scoped Topology

open Real Fill Two Polynomial

variable {q : ℂ} {V : Finset ℂ} {d : ℕ} {S : Finset Chart} {v : Fin d → ℂ}
  {P : ℤ[X]} {ε : ℝ} (D : Data (targets S V) q v) (T : Start S q V)

include D T

theorem mahler (hp : P≠0) (hz : aeval q P=0)
    (he : 0<ε) (W : Finset ℂ) :
    ∀ᶠ k : ℕ in atTop, ∃ A : Finset ℂ, W⊆A ∧ A.card=k ∧
      ((joint S A).card:ℝ)*log k ≤ (k:ℝ)*((d:ℝ)*log (M P)+ε) := by
  let a := D.coeff P
  let b := (d:ℝ)*log (M P)
  let c := (2:ℝ)*S.card+S.card*(((W.card+V.card:ℕ):ℝ)+1)
  let U := fun i : ℕ => D.cap i (max 1 (i^2))
  have hV : ∀ i, 1≤U i := fun i => D.cap_pos _ (le_max_left ..)
  have ha : 0≤a := D.coeff_nonneg hp
  have hb : 0≤b := mul_nonneg (Nat.cast_nonneg _) (log_nonneg (M_one hp))
  have hc : 0≤c := by unfold c;positivity
  have hε := err_small (a+b+c*(a+2*b)) (show 0≤a+2*b by positivity) he
  filter_upwards [eventually_ge_atTop 2,eventually_ge_atTop W.card,eventually_ge_atTop (U 1),hε]
    with k hk hw hu hh
  obtain ⟨n,hn,hSize,hnext⟩ := maximal U hV hk hu
  unfold U at hSize hnext
  rw [max_eq_right (one_le_pow₀ hn)] at hSize
  rw [max_eq_right (one_le_pow₀ (show 1≤n+1 by omega))] at hnext
  obtain ⟨A,hA,hcard,hcost⟩ := estimate D T hn (one_le_pow₀ hn) hw hSize
  have hlog : 0≤log k := log_nonneg (by exact_mod_cast (show 1≤k by omega))
  have hbn : b ≤ b*(1+log n) := le_mul_of_one_le_right hb
    (le_add_of_nonneg_right (log_nonneg (by exact_mod_cast hn)))
  obtain ⟨h₁,h₂⟩ := AnyFill.growth_control hn ha hb hc hbn (D.logs hp hz hn hk hnext)
  have hcost' : ((joint S A).card:ℝ) ≤ (k:ℝ)*(1/n+c/(n:ℝ)^2) := by
    rw [Nat.cast_pow] at hcost
    unfold c
    rw [add_div,←add_assoc]
    exact hcost
  refine ⟨A,hA,hcard,?_⟩
  apply (mul_le_mul_of_nonneg_right hcost' hlog).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (h₂.trans (add_le_add_right (hh n h₁) _)) (by positivity)

theorem universal (he : 0<ε) (W : Finset ℂ) :
    ∀ᶠ k : ℕ in atTop, ∃ A : Finset ℂ, W⊆A ∧ A.card=k ∧
      ((joint S A).card:ℝ)*log k ≤
        (k:ℝ)*(d*log (log k)+(d*log D.C+2*S.card)+ε) := by
  have ht : Tendsto (fun k : ℕ => log (k:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hu := logScale_nonneg d D.C
  have hδ := half_pos he
  have herr := err_small (logErr d D.C S.card (W.card+V.card)) hu hδ
  have hd : Tendsto (fun k : ℕ => (d:ℝ)/log k) atTop (nhds 0) := tendsto_const_nhds.div_atTop ht
  filter_upwards [eventually_ge_atTop 2,eventually_ge_atTop W.card,AnyFill.grow hu 2,
    ht.eventually (eventually_ge_atTop 2),hd.eventually (ge_mem_nhds hδ),herr]
    with k hk hw hg hl hv hε
  change 2 ≤ log (k:ℝ) at hl
  change (d:ℝ)/log k ≤ ε/2 at hv
  let H := ⌈log k⌉₊
  have hH : log k ≤ H := Nat.le_ceil _
  have hH' : (H:ℝ) ≤ log k+1 := (Nat.ceil_lt_add_one (by linarith)).le
  have hp : 1≤H := by exact_mod_cast (show 1 ≤ (H:ℝ) by linarith)
  obtain ⟨n,hn,hsize,hnext⟩ := maximal (major d D.C H) (major_pos _ D.hc hp) hk
    (by simpa only [major,ite_true] using (show 1≤k by omega))
  have hlog := major_log D.hc hp hn hk hnext
  obtain ⟨h₁,h₂⟩ := comparison D.hc hl hn hH hH' hlog S.card (W.card+V.card)
  have hn' := hg n h₁
  have hc := (Nat.mul_le_mul_left (n^3) (D.major_cap H hn')).trans hsize
  obtain ⟨A,hA,hcard,hcost⟩ := estimate D T hn hp hw hc
  refine ⟨A,hA,hcard,?_⟩
  apply (mul_le_mul_of_nonneg_right hcost (by linarith : 0≤log (k:ℝ))).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (h₂.trans (by linarith only [hv,hε n h₁])) (by positivity)

end Cyclic

end ComplexGap

end Directions.Critical
