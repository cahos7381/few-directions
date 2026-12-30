/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.PassageIntegral
public import Lift30.Flows.LawProperAxes

/-!
# Two compact coordinates suffice to count any fixed pair test
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Passage

open MeasureTheory Topology Function
open _root_.Lift30.Row

variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E] [ProperSpace E]
    {ν : ProbabilityMeasure (ℝ × E)} {c : ℕ → ℝ × E} {n : ℕ} {p : ℕ × ℕ}


open Average

def probe (c : ℕ → ℝ × E) (n : ℕ) (p : ℕ × ℕ) (x : ℝ × E) (y : ℝ × E) :
    Clip × Clip := (trim y.1,trim (pairHat c n p (x,y)))

def velocity : C(Clip × Clip,ℝ) := ⟨fun x => x.1,continuous_subtypeVal.comp continuous_fst⟩
def test : C(Clip × Clip,ℝ) := ⟨fun x => |(x.2:ℝ)|,(continuous_subtypeVal.comp continuous_snd).abs⟩

omit [MeasurableSpace E] [BorelSpace E] [ProperSpace E] in
theorem probe_cont (x : ℝ × E) : Continuous (probe c n p x) :=
  (continuous_trim.comp continuous_fst).prodMk
    (continuous_trim.comp ((continuous_pairHat ..).comp (continuous_const.prodMk continuous_id)))

omit [MeasurableSpace E] [BorelSpace E] [ProperSpace E] in
theorem probe_test (x y : ℝ × E) : test (probe c n p x y) = pairHat c n p (x,y) := by
  change |(trim (pairHat c n p (x,y)):ℝ)| = _
  rw [trim_eq (pairHat_bound ..),abs_of_nonneg (pairHat_nonneg ..)]

variable {Ω : Type*} {U : Axis Ω} {x : Ω} {f : Ω → ℝ × E}

theorem compact_row (h : TwoWay U f x ν) {w : ℤ → ℝ × E}
    (hw : ∀ i, w i = f (U.move i x)) :
    RowLaw (fun i => probe c n p (w 0) (w i))
      (ν.map (probe c n p (w 0)) : Measure (Clip × Clip)) := by
  have hf := probe_cont (c := c) (n := n) (p := p) (w 0)
  have ha := orbit_proj h.pos hf
  have hb := orbit_proj h.neg hf
  apply RowLaw.of_birkhoff (T := U.pos) (S := U.neg) (ω := x)
    (f := probe c n p (w 0) ∘ f)
  · intro g
    apply (tendsto_add_atTop_iff_nat 1).mp
    simpa only [integral_orbitLaw] using ProbabilityMeasure.tendsto_integral_of_compactSpace g ha
  · intro g
    apply (tendsto_add_atTop_iff_nat 1).mp
    simpa only [integral_orbitLaw] using ProbabilityMeasure.tendsto_integral_of_compactSpace g hb
  · intro j
    rw [hw j,U.nat_move]
    rfl
  · intro j
    rw [hw (-(_ : ℤ)),U.neg_move]
    rfl

theorem test_limit (h : TwoWay U f x ν) {w : ℤ → ℝ × E}
    (hw : ∀ i, w i = f (U.move i x)) {r : Rank.Profile} (hr : r.Normal)
    (hv : ∀ i, (w i).1 = r.V i) (hs : ∀ i, |r.V i| ≤ 1) :
    Tendsto (fun N => (∑ i ∈ _root_.Lift30.Row.axis (2*N),
      if occursAt r N i then pairHat c n p (w 0,w i) else 0)/(N:ℝ)) atTop
      (𝓝 (partnerTest c n p ν (w 0))) := by
  have hh (i : ℤ) : velocity (probe c n p (w 0) (w i)) = r.V i := by
    change (trim (w i).1 : ℝ) = _
    rw [hv,trim_eq (hs _)]
  have ht := window_limit (v := velocity) (g := test) hr (compact_row h hw)
    (fun y => abs_le.mpr y.1.property) hh
    (fun y => by change abs |(y.2:ℝ)| ≤ 1;rw [abs_abs];exact abs_le.mpr y.2.property)
    (fun y => abs_nonneg _)
  simp only [probe_test] at ht
  change Tendsto _ _ (𝓝 (partnerMean c n p ν (w 0)))
  rw [ProbabilityMeasure.toMeasure_map,integral_map
    (probe_cont _).measurable.aemeasurable (show AEStronglyMeasurable (fun y => |velocity y-r.V 0| * test y)
      ((ν.map (probe c n p (w 0))) : Measure (Clip × Clip)) from ((velocity.continuous.sub continuous_const).abs.mul test.continuous).aestronglyMeasurable)] at ht
  have he : (trim (w 0).1:ℝ) = r.V 0 := by rw [hv,trim_eq (hs _)]
  simp only [partnerMean,rate,he]
  simp only [probe_test] at ht
  exact ht

end Directions.BandGap.Lift.Passage
