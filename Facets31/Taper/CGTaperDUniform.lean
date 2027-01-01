/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Taper.CGTaperDAdaptive

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! The upper error is linear in dimension uniformly up to the square root of log k. -/

namespace ComplexGap

namespace TaperD

open scoped Topology

open Real

namespace Adaptive

variable {D F L s n : ℝ} (S : Adaptive D F L s n)

include S

theorem width_log : log (n*(s+D)) ≤ log L+9/log L := by
  have hn : 0<n := by linarith only [S.height]
  have hs : 0<s := by linarith only [S.width]
  have hL := S.pos
  have hl := S.log_pos
  have hd := S.dim
  have hA : s+D ≤ target D F L+3*D := by
    linarith only [S.finish,S.dim]
  have hB : n*D*log L ≤ 3*L := by
    linarith only [mul_le_mul_of_nonneg_left S.lower hn.le,S.low]
  have hs' : n*(s+D)-L≤n*(3*D) := by
    linarith only [mul_le_mul_of_nonneg_left hA hn.le,S.low]
  have h := log_le_sub_one_of_pos (show 0<n*(s+D)/L by positivity)
  rw [log_div (by positivity) hL.ne'] at h
  have h' : n*(s+D)/L-1≤9/log L := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hs' hl.le,
      hB]
  linarith only [h,h']

theorem budget : n*(D*(log (n*(s+D))-1)-F)+D+(D+3)*log n ≤ L := by
  have hd := S.dim
  have hn : 0<n := by linarith only [S.height]
  have hl := S.log_pos
  have h1 : D+(D+3)*log n ≤ n*(2*D+3)/log L := by
    rw [le_div_iff₀ hl]
    calc
      _ ≤ ((2*D+3)*log L)*log L := by
        apply mul_le_mul_of_nonneg_right _ hl.le
        linarith only [mul_le_mul_of_nonneg_left S.log_small (by positivity : 0≤D+3),
          le_mul_of_one_le_right (by positivity : 0≤D) (show 1≤log L by linarith only [S.large])]
      _ = (log L)^2*(2*D+3) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right S.length (by positivity)
  have h2 := mul_le_mul_of_nonneg_left S.width_log (show 0≤n*D by positivity)
  have h3 := S.low
  have h4 := mul_le_mul_of_nonneg_left (show 2*D+3≤5*D by linarith only [hd])
    (show 0≤n/log L by positivity)
  unfold target at h3
  simp only [div_eq_mul_inv] at h1 h2 h3 h4
  linarith only [h1,h2,h3,h4]

end Adaptive

variable {d s n k : ℕ}

theorem room_dim (hd : 1≤d) (hk : 2≤k) (ha : (d:ℝ)^2≤log k) :
    log d.factorial ≤ d*(log (log k)/2) := by
  have hL : 0<log k := log_pos (by exact_mod_cast (show 1<k from hk))
  have hd' : 0<(d:ℝ) := by positivity
  have hh := log_le_log (show 0<(d.factorial:ℝ) by exact_mod_cast Nat.factorial_pos _)
    (show (d.factorial:ℝ)≤(d:ℝ)^d by exact_mod_cast Nat.factorial_le_pow d)
  rw [log_pow] at hh
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ hd'.le
  have hl := log_le_log hd' ((le_sqrt hd'.le hL.le).mpr ha)
  rwa [log_sqrt hL.le] at hl

theorem Adaptive.cost (hk : 2≤k)
    (S : Adaptive d (log d.factorial) (log k) s n) :
    n^3*cap d s n≤k := by
  have hn : 1≤n := by exact_mod_cast S.height
  have hs : 1≤s := by exact_mod_cast S.width
  have hc : 0<(cap d s n:ℝ) := by exact_mod_cast cap_pos ..
  have hh := (log_cost hs hn d).trans S.budget
  exact_mod_cast (log_le_log_iff (by positivity) (by positivity)).mp hh

end TaperD

open Real TaperD

theorem simplex_upper_uniform {d k : ℕ} {q : ℂ} {W : Finset ℂ}
    (hd : 1≤d) (hk : 2≤k) (hw : W.card≤k)
    (hl : 32≤log (log k)) (ha : (d:ℝ)^2≤log k)
    (hq : q≠0) (hi : Infinite q) (v : Fin d → ℂ) :
    ∃ A : Finset ℂ, W⊆A ∧ A.card=k ∧ ((TaperD.missed A q v).card:ℝ)*log k ≤
      (k:ℝ)*(d*log (log k)-log d.factorial+((W.card:ℝ)+16)*d/log (log k)) := by
  have hL : 0<log (k:ℝ) := log_pos (by exact_mod_cast (show 1<k from hk))
  obtain ⟨s,n,S⟩ := adaptive (by exact_mod_cast hd : 1≤(d:ℝ)) (log_natCast_nonneg d.factorial)
    hL hl ha (room_dim hd hk ha)
  have hn : 1≤n := by exact_mod_cast S.height
  have hs : 1≤s := by exact_mod_cast S.width
  obtain ⟨A,hA,hc,hp⟩ := TaperD.finite hq hi v hs hn hw (S.cost hk)
  refine ⟨A,hA,hc,(mul_le_mul_of_nonneg_right hp hL.le).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (S.error (Nat.cast_nonneg _)) (by positivity)

end ComplexGap

end Directions.Critical
