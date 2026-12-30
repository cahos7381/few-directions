/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Ranks.RankWindows

/-!
# Moving anchors with a prescribed physical mark and asymptotic drift
-/

@[expose] public section
open Filter MeasureTheory
open scoped Classical Topology

namespace Directions.BandGap.Lift.Rank

variable {d : Diagram} {x v : ℤ → ℝ}

/-- The estimate is uniform in all sufficiently large positive and negative labels. -/
def Accurate (d : Diagram) (i : ℤ) (w ε : ℝ) (N : ℕ) : Prop :=
  ∀ j : ℤ, N ≤ j.natAbs → |(d.rank j i:ℝ)-i-j*w| ≤ ε*|(j:ℝ)|

def Site (d : Diagram) (x : ℤ → ℝ) (z w ε : ℝ) (N : ℕ) (i : ℤ) : Prop :=
  |x i-z| ≤ ε ∧ Accurate d i w ε N

def Windows (d : Diagram) (x v : ℤ → ℝ) : Prop :=
  ∀ q : ℤ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ,
    Fills (Site d x (x q) (v q) ε N) ∧ Fills (fun i => Site d x (x q) (v q) ε N (-i))

theorem Diagram.Drifts.accurate (hd : d.Drifts v) (i : ℤ) {ε : ℝ} (he : 0 < ε) :
    ∃ N, Accurate d i (v i) ε N := by
  have h := (Metric.tendsto_nhds.mp (hd i)) (ε/2) (half_pos he)
  obtain ⟨M,hM⟩ := ((eventually_cofinite.mp h).image Int.natAbs).bddAbove
  obtain ⟨R,hR⟩ := exists_nat_gt (|(i:ℝ)|/(ε/2))
  refine ⟨M+R+1,?_⟩
  intro j hj
  have ht : dist ((d.rank j i:ℝ)/j) (v i) < ε/2 := by
    by_contra hn
    have hm := hM ⟨j,hn,rfl⟩
    omega
  have hn : (j:ℝ) ≠ 0 := by exact_mod_cast (show j ≠ 0 by omega)
  have hu : (R:ℝ) ≤ |(j:ℝ)| := by exact_mod_cast (show (R:ℤ) ≤ |j| by rw [← Int.natCast_natAbs]; omega)
  have hv := (div_lt_iff₀ (half_pos he)).mp (hR.trans_le hu)
  rw [Real.dist_eq] at ht
  have hw := mul_le_mul_of_nonneg_left ht.le (abs_nonneg (j:ℝ))
  rw [← abs_mul,mul_sub,mul_div_cancel₀ _ hn] at hw
  rw [show (d.rank j i:ℝ)-i-j*v i = ((d.rank j i:ℝ)-j*v i)-i by ring]
  linarith only [hw,hv,abs_sub ((d.rank j i:ℝ)-j*v i) (i:ℝ)]

theorem Site.widen {i : ℤ} {z w ε z' w' r δ : ℝ} {N : ℕ}
    (h : Site d x z w ε N i) (hx : |z-z'| ≤ r) (hv : |w-w'| ≤ r) (he : ε+r ≤ δ) :
    Site d x z' w' δ N i := by
  refine ⟨(abs_sub_le _ z _).trans ((add_le_add h.1 hx).trans he),?_⟩
  intro j hj
  apply (abs_sub_le _ ((j:ℝ)*w) _).trans
  rw [← mul_sub,abs_mul]
  apply (add_le_add (h.2 j hj) (mul_le_mul_of_nonneg_left hv (abs_nonneg _))).trans
  linarith only [mul_le_mul_of_nonneg_right he (abs_nonneg (j:ℝ))]

def RationalWindows (d : Diagram) (x : ℤ → ℝ) : Prop :=
  ∀ (z w ε : ℚ) (N : ℕ), (∃ i, Site d x z w ε N i) →
    Fills (Site d x z w ε N) ∧ Fills (fun i => Site d x z w ε N (-i))

theorem RationalWindows.full (hr : RationalWindows d x) (hd : d.Drifts v) : Windows d x v := by
  intro i ε he
  have h₀ : 0 < ε/4 := by linarith
  obtain ⟨N,hN⟩ := hd.accurate i h₀
  obtain ⟨z,hz⟩ := exists_rat_near (x i) h₀
  obtain ⟨w,hw⟩ := exists_rat_near (v i) h₀
  obtain ⟨δ,hδ,hδ'⟩ := exists_rat_btwn (show ε/2 < 3*ε/4 by linarith)
  have hi : Site d x (x i) (v i) (ε/4) N i := ⟨by simpa using h₀.le,hN⟩
  have hr' := hr z w δ N ⟨i,hi.widen hz.le hw.le (by linarith)⟩
  rw [abs_sub_comm] at hz hw
  have hall (k) (h : Site d x z w δ N k) : Site d x (x i) (v i) ε N k :=
    h.widen hz.le hw.le (by linarith)
  exact ⟨N,hr'.1.mono hall,hr'.2.mono fun k => hall (-k)⟩

end Directions.BandGap.Lift.Rank
