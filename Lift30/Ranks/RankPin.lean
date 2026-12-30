/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Ranks.RankSqueeze

/-!
# Clock speed and horizontal calibration from a single pair
-/

@[expose] public section
noncomputable section
open Filter
open scoped Classical Topology

namespace Directions.BandGap.Lift.Rank

variable {d : Diagram} {x u τ v : ℤ → ℝ} {a b : ℝ} {p q : ℤ}

theorem Track.pin (h : Track d x u τ v) (ha : 0 < a)
    (hu : Tendsto (avg u) atTop (𝓝 a)) (hd : v q < v p) :
    Tendsto (avg τ) atTop (𝓝 (a*(v p-v q)/(x q-x p))) := by
  let g := v p-v q
  let w := x q-x p
  have hg : 0 < g := sub_pos.mpr hd
  have hw : 0 < w := sub_pos.mpr (h.opposite hd)
  have hs : ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ᶠ n in atTop,
      lo a g w e ≤ avg τ n ∧ avg τ n ≤ hi a g w e := by
    have he : ∀ᶠ e in 𝓝[>] (0:ℝ), 0 < e := self_mem_nhdsWithin
    filter_upwards [he,(eventually_lt_nhds ha).filter_mono nhdsWithin_le_nhds,
      (eventually_lt_nhds hg).filter_mono nhdsWithin_le_nhds,
      (eventually_lt_nhds hw).filter_mono nhdsWithin_le_nhds] with e he he₁ he₂ he₃
    exact h.squeeze hu he he₁ he₂ he₃
  have hl : Tendsto (lo a g w) (𝓝[>] 0) (𝓝 (a*g/w)) := by
    have hh : ContinuousAt (lo a g w) 0 := by
      unfold lo
      fun_prop (disch := simp [hw.ne'])
    simpa only [lo,sub_zero,add_zero] using
      (tendsto_nhdsWithin_of_tendsto_nhds (s:=Set.Ioi (0:ℝ)) hh.tendsto)
  have hr : Tendsto (hi a g w) (𝓝[>] 0) (𝓝 (a*g/w)) := by
    have hh : ContinuousAt (hi a g w) 0 := by
      unfold hi
      fun_prop (disch := simp [hw.ne'])
    simpa only [hi,sub_zero,add_zero] using
      (tendsto_nhdsWithin_of_tendsto_nhds (s:=Set.Ioi (0:ℝ)) hh.tendsto)
  apply tendsto_order.mpr
  constructor
  · intro c hc
    obtain ⟨e,he,he'⟩ := (hs.and (hl.eventually (eventually_gt_nhds hc))).exists
    exact he.mono fun _ hn => he'.trans_le hn.1
  intro c hc
  obtain ⟨e,he,he'⟩ := (hs.and (hr.eventually (eventually_lt_nhds hc))).exists
  exact he.mono fun _ hn => hn.2.trans_lt he'

structure Calibrated (x u τ v : ℤ → ℝ) (a b : ℝ) : Prop where
  positive : 0 < a
  clock : 0 < b
  growth : Slope u a
  rate : Slope τ b
  horizontal : ∀ i k, b*(x k-x i) = a*(v i-v k)

theorem Physical.calibrated (h : Physical d x u τ v) (hw : Windows d x v)
    (ha : 0 < a) (hu : Slope u a) : ∃ b, Calibrated x u τ v a b := by
  obtain ⟨p,q,hp⟩ : ∃ p q, v q < v p := by
    rcases lt_or_gt_of_ne (h.distinct.ne (show (0:ℤ) ≠ 1 by decide)) with he|he
    · exact ⟨1,0,he⟩
    exact ⟨0,1,he⟩
  let b := a*(v p-v q)/(x q-x p)
  have hf : Tendsto (avg τ) atTop (𝓝 b) := (h.forward hw).pin ha hu.1 hp
  have hp' : reflect v (-q) < reflect v (-p) := by simpa [reflect]
  have hr : Tendsto (avg (turn τ)) atTop (𝓝 b) := by
    simpa only [reflect,neg_neg] using (h.backward hw).pin ha hu.2 hp'
  have hb : 0 < b := div_pos (mul_pos ha (sub_pos.mpr hp)) (sub_pos.mpr (h.opposite hp))
  refine ⟨b,ha,hb,hu,⟨hf,hr⟩,?_⟩
  have he {i k} (hik : v k < v i) : b*(x k-x i) = a*(v i-v k) := by
    have he' := tendsto_nhds_unique hf ((h.forward hw).pin ha hu.1 hik)
    exact (eq_div_iff (sub_pos.mpr (h.opposite hik)).ne').mp he'
  intro i k
  by_cases hik : i = k
  · simp [hik]
  rcases lt_or_gt_of_ne (h.distinct.ne hik) with hh|hh
  · linarith only [he hh]
  exact he hh

end Directions.BandGap.Lift.Rank

