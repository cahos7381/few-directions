/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.AxisLimit

/-!
# A dominated pointwise theorem for observables varying with the radius
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Average

open MeasureTheory Topology
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {U V : Axis Ω} {g : Ω → ℝ} {C : ℝ}

/-- Measurable error envelopes, uniform over all larger windows. -/
def envelope (F : ℕ → Ω → ℝ) (g : Ω → ℝ) (N : ℕ) (x : Ω) : ℝ :=
  ⨆ k : ℕ, |F (N+k) x - g x|

variable {F : ℕ → Ω → ℝ}

omit [MeasurableSpace Ω] in
theorem envelope_controls (hb : ∀ n x, |F n x| ≤ C) (hg : ∀ x, |g x| ≤ C)
    {n N : ℕ} (hN : N ≤ n) (x : Ω) : |F n x - g x| ≤ envelope F g N x := by
  have h : BddAbove (Set.range (fun k : ℕ => |F (N + k) x - g x|)) := by
    refine ⟨C + C, ?_⟩
    rintro y ⟨k,rfl⟩
    exact (abs_sub _ _).trans (add_le_add (hb _ _) (hg _))
  simpa only [envelope, Nat.add_sub_of_le hN] using le_ciSup h (n-N)

omit [MeasurableSpace Ω] in
theorem envelope_nonneg (hb : ∀ n x, |F n x| ≤ C) (hg : ∀ x, |g x| ≤ C)
    (N : ℕ) (x : Ω) : 0 ≤ envelope F g N x :=
  (abs_nonneg _).trans (envelope_controls hb hg (le_refl N) x)

omit [MeasurableSpace Ω] in
theorem envelope_bound (hb : ∀ n x, |F n x| ≤ C) (hg : ∀ x, |g x| ≤ C)
    (N : ℕ) (x : Ω) : envelope F g N x ≤ C + C :=
  ciSup_le fun _ => (abs_sub _ _).trans (add_le_add (hb _ _) (hg _))

omit [MeasurableSpace Ω] in
theorem envelope_limit (hb : ∀ n x, |F n x| ≤ C) (hg : ∀ x, |g x| ≤ C)
    {x : Ω} (ht : Tendsto (fun n => F n x) atTop (𝓝 (g x))) :
    Tendsto (fun N => envelope F g N x) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at ht ⊢
  intro ε hε
  obtain ⟨N, hn⟩ := ht (ε/2) (half_pos hε)
  refine ⟨N, fun n h => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (envelope_nonneg hb hg _ _)]
  refine lt_of_le_of_lt (ciSup_le fun k => ?_) (half_lt_self hε)
  simpa only [Real.dist_eq] using (hn (n+k) (by omega)).le

theorem Axis.Preserves.moving (hU : U.Preserves μ) (hm : ∀ n, Measurable (F n))
    (hb : ∀ n x, |F n x| ≤ C) (hg : Measurable g) (hc : ∀ x, |g x| ≤ C)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (g x))) :
    ∀ᵐ x ∂μ, Tendsto (fun n => U.avg (F n) n x) atTop (𝓝 (upper U.pos g x)) := by
  have hm' (N : ℕ) : Measurable (envelope F g N) :=
    Measurable.iSup fun k => by
      simpa only [Real.norm_eq_abs, Pi.sub_apply] using ((hm (N+k)).sub hg).norm
  have hp := envelope_nonneg hb hc
  have hu := envelope_bound hb hc
  have hx := upper_vanish (hU 1) hm' hp hu (ht.mono fun _ h => envelope_limit hb hc h)
  have hlim (N : ℕ) := hU.limit (hm' N) (fun x =>
    (abs_of_nonneg (hp N x)).le.trans (hu N x))
  filter_upwards [hx, ae_all_iff.mpr hlim, hU.limit hg hc] with x h₀ h₁ h₂
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨N, hn⟩ := exists_lt_of_ciInf_lt (h₀.trans_lt (half_pos hε))
  filter_upwards [eventually_ge_atTop N, (h₁ N).eventually (gt_mem_nhds hn),
    Metric.tendsto_nhds.mp h₂ (ε/2) (half_pos hε)] with n hn' ha hb'
  refine (dist_triangle _ (U.avg g n x) _).trans_lt ?_
  have he : dist (U.avg (F n) n x) (U.avg g n x) < ε / 2 := by
    rw [Real.dist_eq]
    exact (U.avg_abs_sub_le _ _ _ _).trans_lt
      ((U.avg_mono (envelope_controls hb hc hn') n x).trans_lt ha)
  exact (add_lt_add he hb').trans_eq (add_halves ε)

theorem square_limit (hU : U.Preserves μ) (hV : V.Preserves μ)
    (hg : Measurable g) (hb : ∀ x, |g x| ≤ C) :
    ∀ᵐ x ∂μ, Tendsto (fun n => U.avg (V.avg g n) n x) atTop
      (𝓝 (upper U.pos (upper V.pos g) x)) :=
  hU.moving (hV.measurable hg) (V.avg_bound hb)
    (measurable_upper (hV 1).measurable hg) (abs_upper_le hb V.pos) (hV.limit hg hb)

end Directions.BandGap.Lift.Average
