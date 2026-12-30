/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Ranks.RankTrack

/-!
# Comparison at the two sides of the encounter rank

At time n, a test particle p has passed anchors near q slightly below
(v p - v q)n and has not passed anchors slightly above it.
-/

@[expose] public section
open Filter
open scoped Classical Topology

namespace Directions.BandGap.Lift.Rank

variable {d : Diagram} {x u τ v : ℤ → ℝ} {p q : ℤ} {δ : ℝ}

theorem Diagram.Drifts.error (hd : d.Drifts v) (p : ℤ) (he : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, |(d.rank n p:ℝ)-(n:ℝ)*v p| ≤ δ*n := by
  have ht : Tendsto (fun n : ℕ => (d.rank n p:ℝ)/(n:ℝ)) atTop (𝓝 (v p)) := by
    simpa only [Function.comp_def,Int.cast_natCast] using
      (show Tendsto (fun j => (d.rank j p:ℝ)/(j:ℝ)) cofinite (𝓝 (v p)) from hd p).comp
        (tendsto_natCast_atTop_atTop.mono_right atTop_le_cofinite)
  filter_upwards [Metric.tendsto_nhds.mp ht δ he,eventually_gt_atTop 0] with n hn hn'
  have h₀ : (n:ℝ) ≠ 0 := by exact_mod_cast hn'.ne'
  rw [Real.dist_eq] at hn
  have hw := mul_le_mul_of_nonneg_left hn.le (abs_nonneg (n:ℝ))
  rw [← abs_mul,mul_sub,mul_div_cancel₀ _ h₀,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n),mul_comm _ δ] at hw
  exact hw

theorem Accurate.at_nat {n N : ℕ} (h : Accurate d q (v p) δ N) (hn : N ≤ n) :
    |(d.rank n q:ℝ)-q-(n:ℝ)*v p| ≤ δ*n := by
  simpa only [Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n)] using
    h n (by simpa using hn)

def Bracket (u τ : ℤ → ℝ) (p : ℤ) (d w ε : ℝ) (n : ℕ) : Prop :=
  ∃ i k : ℤ, (d-ε)*n < (i:ℝ) ∧ (i:ℝ) < d*n ∧ d*n < (k:ℝ) ∧ (k:ℝ) < (d+ε)*n ∧
    u i-u p ≤ (w+ε)*τ n ∧ (w-ε)*τ n ≤ u k-u p

theorem Track.bracket (h : Track d x u τ v) (p q : ℤ)
    (he : 0 < δ) (hd : δ < v p-v q) :
    ∀ᶠ n : ℕ in atTop, Bracket u τ p (v p-v q) (x q-x p) δ n := by
  let e := δ/8
  let g := v p - v q
  have he₀ : 0 < e := by unfold e; linarith
  obtain ⟨N,hN⟩ := h.sites q e he₀
  have hl := hN (g-δ) (g-δ/2) (sub_pos.mpr hd) (by linarith)
  have hr := hN (g+δ/2) (g+δ) (by unfold g; linarith) (by linarith)
  filter_upwards [hl,hr,h.drifts.error p he₀,eventually_ge_atTop N] with n hi hk hp hn
  obtain ⟨i,hil,hir,hix,hi⟩ := hi
  obtain ⟨k,hkl,hkr,hkx,hk⟩ := hk
  have ht : 0 ≤ τ n := h.origin ▸ h.seconds (Int.natCast_nonneg n)
  have hh : 0 ≤ δ*n := mul_nonneg he.le (Nat.cast_nonneg _)
  have hi' := abs_le.mp (hi.at_nat hn)
  have hk' := abs_le.mp (hk.at_nat hn)
  have hp' := abs_le.mp hp
  unfold g at hil hir hkl hkr
  unfold e at hi' hk' hp' hix hkx
  have h₁ : d.rank n i < d.rank n p := by
    have : (d.rank n i:ℝ) < (d.rank n p:ℝ) := by linarith only [hi'.2,hp'.1,hir,hh]
    exact_mod_cast this
  have h₂ : d.rank n p < d.rank n k := by
    have : (d.rank n p:ℝ) < (d.rank n k:ℝ) := by linarith only [hk'.1,hp'.2,hkl,hh]
    exact_mod_cast this
  refine ⟨i,k,hil,by linarith only [hir,hh],by linarith only [hkl,hh],hkr,?_,?_⟩
  · exact (h.compare h₁).trans
      (mul_le_mul_of_nonneg_right (by linarith only [(abs_le.mp hix).2,he]) ht)
  have hw := mul_le_mul_of_nonneg_right (show x q-x p-δ ≤ x k-x p by
    linarith only [(abs_le.mp hkx).1,he]) ht
  linarith only [hw,h.compare h₂]

end Directions.BandGap.Lift.Rank
