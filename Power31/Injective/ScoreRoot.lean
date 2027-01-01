/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Injective.ScoreLimits

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average

namespace Drawing
variable {B : ℝ} {x : State B} {μ : Measure (State B)}

variable {z u : ℤ → ℝ} {i k j : ℤ}

open _root_.Lift30
namespace Score

variable {L m t c d : ℝ} {π : ProbabilityMeasure MacroPoint} {p : MacroPoint}

def root (L m : ℝ) (π : ProbabilityMeasure MacroPoint) (t : ℝ) :=
  Classical.epsilon fun c => net L m π t c = 0

theorem Live.vanish (h : Live L m t π) : net L m π t (root L m π t) = 0 := by
  have ha := (net_neg_top L m t π).eventually_const_lt h.positive
  have hb := (net_top L m t π).eventually_lt_const (neg_neg_of_pos h.positive)
  obtain ⟨c,hc,hc',hc''⟩ := (ha.and (hb.and (eventually_gt_atTop 0))).exists
  have hh : Continuous (net L m π t) :=
    (net_cont L m π).comp ((continuous_const (y:=t)).prodMk continuous_id)
  obtain ⟨d,_,hd⟩ := intermediate_value_Icc' (neg_le_self hc''.le) hh.continuousOn
    (show (0:ℝ) ∈ Set.Icc (net L m π t c) (net L m π t (-c)) from ⟨hc'.le,hc.le⟩)
  exact Classical.epsilon_spec (p:=fun c => net L m π t c = 0) ⟨d,hd⟩

theorem Live.root_eq (h : Live L m t π) (hc : net L m π t c = 0) :
    c = root L m π t := h.strict.injective (hc.trans h.vanish.symm)

theorem root_cont (h : ∀ᶠ s in 𝓝 t, Live L m s π) :
    ContinuousAt (root L m π) t := by
  have ht := h.self_of_nhds
  have hh (c : ℝ) : Continuous (fun s => net L m π s c) :=
    (net_cont L m π).comp (continuous_id.prodMk (continuous_const (y:=c)))
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have he := ht.strict ha
    rw [ht.vanish] at he
    filter_upwards [h,continuousAt_const.eventually_lt (hh a).continuousAt he] with s hs hs'
    exact hs.strict.lt_iff_gt.mp (by rw [hs.vanish]; exact hs')
  intro b hb
  have he := ht.strict hb
  rw [ht.vanish] at he
  filter_upwards [h,(hh b).continuousAt.eventually_lt continuousAt_const he] with s hs hs'
  exact hs.strict.lt_iff_gt.mp (by rw [hs.vanish]; exact hs')

def weighted (L m : ℝ) (π : ProbabilityMeasure MacroPoint) (t c : ℝ) :=
  Second.weight c * net L m π t c

theorem weighted_joint (L m : ℝ) :
    Continuous (fun z : ProbabilityMeasure MacroPoint × (ℝ × ℝ) =>
      weighted L m z.1 z.2.1 z.2.2) := by
  have hs : Continuous (fun c => Second.weight c) :=
    continuous_const.div (continuous_const.add continuous_id.abs) (by intros; positivity)
  exact (hs.comp (continuous_snd.comp continuous_snd)).mul (net_joint L m)

theorem weighted_nhd (hv : net L m π t c ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ W ∈ 𝓝 π, ∃ Y ∈ 𝓝 (t,c), ∀ ν ∈ W, ∀ y ∈ Y,
      ε < |weighted L m ν y.1 y.2| := by
  let B := |weighted L m π t c|
  have hB : 0 < B := abs_pos.mpr (mul_ne_zero (Second.weight_pos _).ne' hv)
  have hh := continuousAt_const.eventually_lt
    ((weighted_joint L m).continuousAt (x:=(π,t,c))).abs
    (show B/2 < B by linarith)
  obtain ⟨W,hW,Y,hY,hy⟩ := mem_nhds_prod_iff.mp hh
  exact ⟨B/2,by positivity,W,hW,Y,hY,fun ν hν y hy' =>
    hy (show (ν,y) ∈ W ×ˢ Y from ⟨hν,hy'⟩)⟩

theorem weighted_near {q : MacroPoint} (hne : PairSignal.gap (p,q) ≠ 0)
    (ht : |PairSignal.time (p,q)| < 3/2)
    (hv : net L m π (PairSignal.time (p,q)) (PairSignal.value (p,q)) ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ W ∈ 𝓝 π, ∃ U ∈ 𝓝 p, ∃ V ∈ 𝓝 q, ∀ ν ∈ W, ∀ x ∈ U, ∀ y ∈ V,
      PairSignal.gap (x,y) ≠ 0 ∧ |PairSignal.time (x,y)| < 2 ∧
      ε < |weighted L m ν (PairSignal.time (x,y)) (PairSignal.value (x,y))| := by
  obtain ⟨ε,hε,W,hW,Y,hY,hy⟩ := weighted_nhd hv
  have hz := ((PairSignal.time_cont hne).prodMk_nhds (PairSignal.value_cont hne)).eventually
    (show ∀ᶠ z in 𝓝 (PairSignal.time (p,q),PairSignal.value (p,q)), z ∈ Y from hY)
  have hu := PairSignal.gap_cont.continuousAt.eventually_ne hne
  have h₁ := (PairSignal.time_cont hne).abs.eventually_lt continuousAt_const
    (ht.trans (show (3:ℝ)/2 < 2 by norm_num))
  obtain ⟨U,hU,V,hV,huv⟩ := mem_nhds_prod_iff.mp ((hu.and h₁).and hz)
  refine ⟨ε,hε,W,hW,U,hU,V,hV,?_⟩
  intro ν hν x hx y hy'
  obtain ⟨⟨hg,ht⟩,he⟩ := huv (show (x,y) ∈ U ×ˢ V from ⟨hx,hy'⟩)
  exact ⟨hg,ht,hy ν hν _ he⟩

end Score
end Drawing
end Directions.BandGap.Lift.Rank.Wild
