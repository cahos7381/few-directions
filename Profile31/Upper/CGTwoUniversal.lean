/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Upper.CGTwoLog
public import Profile31.Upper.CGTwoFinite

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! The universal bound for two heights has a bounded additive remainder. -/

namespace ComplexGap

namespace Two

open Real Fill

variable {S : Finset Chart} {q : ℂ} {n H d : ℕ} {v : Fin d → ℂ} {ε : ℝ}

namespace Data

variable (D : Data S q v)

theorem major_cap (H : ℕ) (hn : 2≤n) : D.cap n H ≤ major d D.C H n := by
  rw [major,ite_eq_right (show n≠1 by omega),pow_mul]
  exact Nat.pow_le_pow_left (count_words _ _ _) _

theorem universal (hq : q≠0) (hs : Left S q) (he : 0<ε) (W : Finset ℂ) :
    ∀ᶠ k : ℕ in atTop, ∃ A : Finset ℂ, W⊆A ∧ A.card=k ∧
      ((joint S A).card:ℝ)*log k ≤
        (k:ℝ)*(d*log (log k)+(d*log D.C+2*S.card)+ε) := by
  have ht : Tendsto (fun k : ℕ => log (k:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hu := logScale_nonneg d D.C
  have hδ := half_pos he
  have herr := err_small (logErr d D.C S.card W.card) hu hδ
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
  obtain ⟨h₁,h₂⟩ := comparison D.hc hl hn hH hH' hlog S.card W.card
  have hn' := hg n h₁
  have hc := (Nat.mul_le_mul_left (n^3) (D.major_cap H hn')).trans hsize
  obtain ⟨A,hA,hcard,hcost⟩ := D.estimate hq hs hn hp hw hc
  refine ⟨A,hA,hcard,?_⟩
  apply (mul_le_mul_of_nonneg_right hcost (by linarith : 0≤log (k:ℝ))).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (h₂.trans (by linarith only [hv,hε n h₁])) (by positivity)

end Data

end Two

end ComplexGap

end Directions.Critical
