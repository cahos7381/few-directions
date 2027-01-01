/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Repeated.ObserverNull

/-!
# Recovering support without a quantitative gap between watches
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild.Drawing.Repeated

open MeasureTheory Topology Function Average
open Wild.Paths Projection.Raw Wiring Angles Angles.Repeated

variable {B : ℝ} {P : ℕ → Finset ℂ} {h : Boards P B} {x : State B}
  {p : ℕ → ℕ} {w : ℕ → Tail.Window} {z u : ℤ → ℝ} {g : ℕ → ℝ}
  {S : ℕ → Sheet B} {i k l j d : ℤ}
  {D L N T H K C a R m q I b : ℕ} {A : ℝ} {t r : ℤ}


theorem limit_bound {f : ℕ → ℝ} {c : ℝ} (hf : Tendsto f atTop (𝓝 c)) :
    ∀ᶠ n in atTop, |f n| ≤ (n:ℝ)+8 := by
  filter_upwards [hf.abs.eventually (gt_mem_nhds (show |c| < |c|+1 by linarith)),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop |c|)]
    with n hn hn'
  change |f n| < |c|+1 at hn
  change |c| ≤ (n:ℝ) at hn'
  linarith

theorem horizontal_bound (hd : Reads x S w) (hr : Regular x) (h₃ : (system B).Three x)
    (hxy : (system B).speed x i ≠ (system B).speed x l) (k : ℤ) :
    ∀ᶠ n in atTop, let Q := bead S w n
      Angles.reach (Q i) (Q k) ≤ ((n:ℝ)+8) * Angles.reach (Q i) (Q l) := by
  have hg := (hd.model hr h₃).1
  have hne : ∀ᶠ n in atTop, Xcoord S w n l ≠ Xcoord S w n i := by
    rcases lt_or_gt_of_ne hxy with h|h
    · exact (hg.order h).mono fun _ hn => hn.ne
    exact (hg.order h).mono fun _ hn => hn.ne'
  filter_upwards [limit_bound (hg.anchored_gap hxy k i),hne] with n hn hn'
  simp only [Angles.reach,Complex.sub_re]
  rw [abs_div] at hn
  exact (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hn'))).mp hn

theorem nearby_support (hd : Reads x S w) (hr : Regular x) (h₃ : (system B).Three x)
    (hxy : (system B).speed x i ≠ (system B).speed x l)
    (hxz : (system B).speed x i ≠ (system B).speed x j)
    (hcross : (system B).Swap x 0 i l)
    (hnear : (system B).Near x L 0 l j) :
    ∀ᶠ n in atTop, Support (S n).points ((n:ℝ)+8) L (bead S w n i,bead S w n l) := by
  obtain ⟨t,ht,hyz⟩ := hnear
  rw [zero_add] at hyz
  have hb := mem_Icc.mp ht
  filter_upwards [horizontal_bound hd hr h₃ hxy j,horizontal_bound hd hr h₃ hxz l,
    hd.mem j,hd.cut_eq hyz,hd.cut_eq ((system B).swap_symm hcross),hd.col_diff t 0]
    with n h₁ h₂ hmem hc hc' hdiff
  refine ⟨bead S w n j,mem_filter.mpr ⟨hmem,h₂,h₁⟩,?_⟩
  change Close L (cut S w n l j) (cut S w n l i)
  rw [hc,hc',Close]
  omega

theorem gate_exists (hd : Deep x) (hv : Valid x.1) (hr : Regular x)
    (hi : (system B).speed x 0 < (system B).speed x j)
    (hj : (system B).speed x j < (system B).speed x d)
    (hc : (system B).Clear x L 0 0 k d j) :
    ∃ n : ℕ, x ∈ gate B ((n:ℝ)+8) L d := by
  by_contra! h
  have fail (n : ℕ) : ∃ (S : Sheet B) (w : Tail.Window),
      ¬TwoSided S.points ((n:ℝ)+8) L (S.pointAt w 0,S.pointAt w d) ∧
      dist x (S.state w) < 1/((n:ℝ)+1) := by
    have hcl : x ∈ closure (failed B ((n:ℝ)+8) L d) :=
      Set.notMem_compl_iff.mp (h n)
    obtain ⟨y,⟨S,w,rfl,hbad⟩,hy⟩ := Metric.mem_closure_iff.mp hcl
      (1/((n:ℝ)+1)) (by positivity)
    exact ⟨S,w,hbad,hy⟩
  choose S w hn he using fail
  have hread : Reads x S w := by
    refine ⟨hd,hv,Metric.tendsto_nhds.mpr ?_⟩
    intro ε hε
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually
      (gt_mem_nhds hε)] with n hε'
    rw [dist_comm]
    exact (he n).trans hε'
  have hxy := hi.trans hj
  have h₃ : (system B).Three x := ⟨0,j,d,hi.ne,hxy.ne,hj.ne⟩
  obtain ⟨_,hcross,hxz,hyz,_⟩ := hc.1
  obtain ⟨n,h₁,h₂⟩ :=
    ((nearby_support hread hr h₃ hxy.ne hi.ne hcross hyz).and
      (nearby_support hread hr h₃ hxy.ne' hj.ne' ((system B).swap_symm hcross) hxz)).exists
  exact hn n ⟨h₁,h₂⟩

end Directions.BandGap.Lift.Rank.Wild.Drawing.Repeated
