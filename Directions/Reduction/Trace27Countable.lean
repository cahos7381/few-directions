module

public import Directions.Reduction.Trace27Pass

/-!
# From countable half-open tests to every bounded open-interval test
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

open Filter
open scoped Topology

variable {γ : Measure ℝ} {L R : ℝ} {γs : ℕ → Measure ℝ} {Ls : ℕ → ℝ}

/-- A countable test family. Only the limiting law is required to be atomless. -/
def RationalTests (L : ℝ) (γ : Measure ℝ) : Prop :=
  ∀ a b c d : ℚ, Disjoint (Ioc (a : ℝ) b) (Ioc (c : ℝ) d) →
    ∀ r : ℚ, (r : ℝ) ∈ Ioo (0 : ℝ) 1 →
    PassAt L γ (γ.restrict (Ioc (a : ℝ) b)) (γ.restrict (Ioc (c : ℝ) d))
      ((r : ℝ) * (mass (γ.restrict (Ioc (a : ℝ) b)) + mass (γ.restrict (Ioc (c : ℝ) d))))

theorem rational_tests_limit [IsFiniteMeasure γ] [NullSingletonClass γ]
    [∀ j, IsFiniteMeasure (γs j)]
    (hw : WeakCDF γs γ) (hB : InBox γ R) (hb : ∀ j, InBox (γs j) R)
    (hl : Tendsto Ls atTop (𝓝 L)) (h : ∀ j, RationalTests (Ls j) (γs j)) :
    RationalTests L γ := by
  intro a b c d hdis r hr
  exact pass_fraction_limit hw (hw.restrict_Ioc a b) (hw.restrict_Ioc c d)
    hB (hB.restrict _) (hB.restrict _) hb (fun j => (hb j).restrict _)
    (fun j => (hb j).restrict _) hl tendsto_const_nhds
    (fun j => h j a b c d hdis r hr)

theorem rational_above {a b : ℝ} (hab : a < b) :
    ∃ q : ℕ → ℚ, (∀ j, (q j : ℝ) ∈ Ioo a b) ∧
      Tendsto (fun j => (q j : ℝ)) atTop (𝓝 a) := by
  have hs (j : ℕ) : ∃ q : ℚ, a < (q : ℝ) ∧ (q : ℝ) < min b (a + 1 / (j + 1 : ℝ)) :=
    exists_rat_btwn (lt_min hab (lt_add_of_pos_right _ (by positivity)))
  choose q hq hq' using hs
  refine ⟨q, fun j => ⟨hq j, (hq' j).trans_le (min_le_left _ _)⟩, ?_⟩
  have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add a
  rw [add_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun j => (hq j).le) (fun j => (hq' j).le.trans (min_le_right _ _))

theorem rational_inside (a b : ℝ) :
    ∃ u v : ℕ → ℚ, (∀ j, Ioc (u j : ℝ) (v j : ℝ) ⊆ Ioo a b) ∧
      Tendsto (fun j => (u j : ℝ)) atTop (𝓝 a) ∧ Tendsto (fun j => (v j : ℝ)) atTop (𝓝 b) := by
  obtain ⟨u, hu, htu⟩ := rational_above (show a < a + 1 by linarith)
  obtain ⟨v, hv, htv⟩ := rational_above (show -b < -b + 1 by linarith)
  refine ⟨u, fun j => -v j, ?_, htu, ?_⟩
  · intro j x hx
    refine ⟨(hu j).1.trans hx.1, hx.2.trans_lt ?_⟩
    rw [Rat.cast_neg]
    linarith only [(hv j).1]
  · simpa only [Rat.cast_neg, neg_neg] using htv.neg

theorem fixed_law_moving_interval [IsFiniteMeasure γ] [NullSingletonClass γ]
    {a b : ℝ} {u v : ℕ → ℝ}
    (hu : Tendsto u atTop (𝓝 a)) (hv : Tendsto v atTop (𝓝 b)) :
    WeakCDF (fun j => γ.restrict (Ioc (u j) (v j))) (γ.restrict (Ioo a b)) := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  intro x
  have he (c d : ℝ) :
      lineCDF (γ.restrict (Ioc c d)) x = max (lineCDF γ (min d x) - lineCDF γ c) 0 := by
    rw [lineCDF, measureReal_restrict_apply measurableSet_Iic, inter_comm, Ioc_inter_Iic,
      lineCDF_Ioc_max]
  simp_rw [he]
  have hc := lineCDF_cont γ
  exact (((hc.tendsto _).comp (hv.min tendsto_const_nhds)).sub
    ((hc.tendsto _).comp hu)).max tendsto_const_nhds

theorem all_interval_tests [IsFiniteMeasure γ] [NullSingletonClass γ]
    (hb : InBox γ R) (h : RationalTests L γ) : IntervalTests L γ := by
  intro a b c d hdis r hr
  obtain ⟨u, v, huv, hu, hv⟩ := rational_inside a b
  obtain ⟨w, z, hwz, hw, hz⟩ := rational_inside c d
  obtain ⟨q, hq, hq'⟩ := rational_above hr.2
  have hγ : WeakCDF (fun _ => γ) γ := fun _ => tendsto_const_nhds
  exact pass_fraction_limit hγ (fixed_law_moving_interval hu hv)
    (fixed_law_moving_interval hw hz) hb (hb.restrict _) (hb.restrict _) (fun _ => hb)
    (fun _ => hb.restrict _) (fun _ => hb.restrict _) tendsto_const_nhds hq'
    (fun j => h _ _ _ _ (hdis.mono (huv j) (hwz j)) (q j) ⟨hr.1.trans (hq j).1, (hq j).2⟩)

theorem interval_tests_limit [IsFiniteMeasure γ] [NullSingletonClass γ]
    [∀ j, IsFiniteMeasure (γs j)]
    (hw : WeakCDF γs γ) (hB : InBox γ R) (hb : ∀ j, InBox (γs j) R)
    (hl : Tendsto Ls atTop (𝓝 L)) (h : ∀ j, RationalTests (Ls j) (γs j)) :
    IntervalTests L γ :=
  all_interval_tests hB (rational_tests_limit hw hB hb hl h)

end Trace
end Directions
