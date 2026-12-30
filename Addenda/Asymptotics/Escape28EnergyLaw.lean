module

public import Addenda.Asymptotics.Escape28Chord

/-!
# The exact least self-energy of an interval of given chord mass
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter

namespace Directions.BandGap.Escape28.Radial

open Slab Trace

variable {W a b r z x l u : ℝ} {μ : Measure ℝ}

def cumulative (W a b x : ℝ) :=
  endpoint W x + (H W a+H W b)*A W x - (A W a+A W b)*H W x

theorem dC (W a b x : ℝ) :
    HasDerivAt (cumulative W a b) (density W x*pot W a b x) x := by
  convert! ((dE W x).add ((dA W x).const_mul (H W a+H W b))).sub
    ((dH W x).const_mul (A W a+A W b)) using 1
  unfold price pot
  ring

theorem law_energy (h : W ∈ Icc (0:ℝ) 1) (hl : a ≤ l) (hlu : l ≤ u) (hu : u ≤ b) :
    energy (law W l u) (law W a b) = cumulative W a b u - cumulative W a b l := by
  apply Eq.trans _ (primitive h hlu (pot W a b) (cumulative W a b)
    (by unfold pot A H; fun_prop) (dC W a b))
  apply integral_congr_ae
  exact (law_mem ..).mono fun _ hx => law_value h (hl.trans hx.1.le) (hx.2.trans hu)

set_option maxHeartbeats 600000 in
theorem self_energy (h : W ∈ Icc (0:ℝ) 1) (hab : a ≤ b) :
    energy (law W a b) (law W a b) = J W (mass (law W a b)) (b-a) := by
  rw [law_energy h le_rfl hab le_rfl,law_mass h hab]
  unfold cumulative endpoint J A H M
  ring

theorem chord_mass (h : W ∈ Icc (0:ℝ) 1) : mass (chord W) = 2*H W 1 := by
  rw [chord,law_mass h (by norm_num),H_zero,sub_zero]
  unfold H
  ring

theorem clipped (W a b : ℝ) :
    ∃ x y : ℝ, 0 ≤ x ∧ x ≤ y ∧ y ≤ 2 ∧ (chord W).restrict (Ioc a b) = law W x y := by
  by_cases hh : max a 0 ≤ min b 2
  · refine ⟨_,_,le_max_right _ _,hh,min_le_right _ _,?_⟩
    rw [chord,law,Measure.restrict_restrict measurableSet_Ioc,Ioc_inter_Ioc]
    rfl
  refine ⟨0,0,le_rfl,le_rfl,by norm_num,?_⟩
  rw [chord,law,Measure.restrict_restrict measurableSet_Ioc,Ioc_inter_Ioc,
    Ioc_eq_empty (not_lt.mpr (le_of_not_ge hh)),law,Ioc_self]

theorem interval_floor (h : W ∈ Icc (0:ℝ) 1) (hr : 0 ≤ r) (a b : ℝ) :
    let P := (chord W).restrict (Ioc a b)
    endpoint W r + price W r*(mass P-H W r) ≤ energy P P := by
  obtain ⟨x,y,hx,hxy,hy,he⟩ := clipped W a b
  dsimp only
  rw [he,self_energy h hxy,law_mass h hxy]
  exact compressed h hx hxy hy hr

theorem pair_floor (h : W ∈ Icc (0:ℝ) 1) (hr : 0 ≤ r) {a b c d : ℝ}
    (hm : mass ((chord W).restrict (Ioc a b)) + mass ((chord W).restrict (Ioc c d)) = 2*H W r) :
    let P := (chord W).restrict (Ioc a b)
    let Q := (chord W).restrict (Ioc c d)
    endpoint W r ≤ (energy P P+energy Q Q)/2 := by
  dsimp only
  linarith only [interval_floor h hr a b,interval_floor h hr c d,congrArg (price W r * ·) hm]

def G (W : ℝ) := pot W 0 2

theorem chord_value (h : W ∈ Icc (0:ℝ) 1) (hx : x ∈ Icc (0:ℝ) 2) :
    Slab.value (chord W) x = G W x := law_value h hx.1 hx.2

theorem G_symm (W x : ℝ) : G W (2-x) = G W x := by unfold G pot H A; ring

theorem dG (W x : ℝ) : HasDerivAt (G W) (2*H W x-2*H W 1) x := by
  have h := ((dH W x).const_mul 2).sub_const (H W 0)
  have h' := ((dA W x).const_mul 2).sub_const (A W 0)
  convert! (h'.sub_const (A W 2)).sub
    (((hasDerivAt_id' x).const_sub 1).mul (h.sub_const (H W 2))) using 1
  unfold H
  ring

theorem G_anti (h : W ∈ Icc (0:ℝ) 1) : AntitoneOn (G W) (Iic 1) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iic _)
    (show Continuous (G W) from continuous_iff_continuousAt.mpr fun x => (dG W x).continuousAt).continuousOn
    (fun x _ => (dG W x).hasDerivWithinAt) ?_
  intro x hx
  have hh : x ≤ 1 := interior_subset hx
  linarith [(H_mono h).monotone hh]

theorem G_center (h : W ∈ Icc (0:ℝ) 1) (hl : r ≤ x) (hu : x ≤ 2-r) :
    G W x ≤ G W r := by
  rcases le_total x 1 with hh|hh
  · exact G_anti h (hl.trans hh) hh hl
  rw [← G_symm W x]
  exact G_anti h (show r ≤ 1 by linarith) (show 2-x ≤ 1 by linarith) (by linarith)

end Directions.BandGap.Escape28.Radial
