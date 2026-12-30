/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.JointInfinite
/-!
# Detecting the smallest limiting height from finite optimal prefixes
-/

@[expose] public section
noncomputable section
open Filter
open scoped Classical Topology

namespace Directions.BandGap.Lift.Drop.Joint

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n M t k j q p Q b : ℕ} {x y α : ℝ} {f : ℕ → ℕ}

/-- At the bottom of the profile, each fixed number of layers works
eventually. The converse only asks for absence of strict cost savings. -/
theorem floor_iff (h : Five) {s : ℕ → ℕ} (hs : Tendsto s atTop atTop) :
    Tendsto (fun i => Z 2 (s i)) atTop (𝓝 (1/2)) ↔
      ∀ q, 2≤q → ∀ᶠ i in atTop, ¬blocked (s i) q := by
  constructor
  · intro hx q hq
    have ht : 1/2<threshold q := by
      rcases hq.eq_or_lt with rfl|hl
      · rw [threshold_two];norm_num
      exact (threshold_bounds hl).1
    exact (prefix_below h hs hx hq ht).mono fun _ hp => hp.unblocked hq
  intro hh
  rw [Metric.tendsto_nhds]
  intro ε hε
  by_contra! hb
  have he : ∀ᶠ i in atTop, Z 2 (s i) ∈ Set.Icc (0:ℝ) 2 := by
    filter_upwards [hs.eventually nonnegative,hs.eventually
      (tail_bound h (by decide : 0<1) (by norm_num : 1 / ((1:ℕ):ℝ)<2))] with i hl hu
    exact ⟨hl 2 le_rfl,(hu 2 le_rfl).le⟩
  obtain ⟨r,hr,hh'⟩ := frequently_iff_seq_forall.mp (hb.and_eventually he)
  obtain ⟨x,_,v,hv,hx⟩ := isCompact_Icc.tendsto_subseq (fun i => (hh' i).2)
  let f := s ∘ r ∘ v
  have hf : Tendsto f atTop atTop := hs.comp (hr.comp hv.tendsto_atTop)
  have hy : Tendsto (fun i => Z 2 (f i)) atTop (𝓝 x) := hx
  have hlo : 1/2≤x := (first_limit.mp ((subsequence _).mpr
    (MapClusterPt.of_comp hf hy.mapClusterPt))).1
  have hhi : x≤1/2 := by
    apply ge_of_tendsto threshold_limit
    filter_upwards [eventually_ge_atTop 2] with q hq
    by_contra! hx'
    have hB := blocked_above h hf hy hq hx'
    have hN := (hr.comp hv.tendsto_atTop).eventually (hh q hq)
    obtain ⟨i,h1,h2⟩ := (hB.and hN).exists
    exact h2 h1
  rw [le_antisymm hhi hlo] at hy
  obtain ⟨i,hi⟩ := (Metric.tendsto_nhds.mp hy ε hε).exists
  exact (not_lt_of_ge (hh' (v i)).1) hi

theorem floor_iff_prefix (h : Five) {s : ℕ → ℕ} (hs : Tendsto s atTop atTop) :
    Tendsto (fun i => Z 2 (s i)) atTop (𝓝 (1/2)) ↔
      ∀ q, 2≤q → ∀ᶠ i in atTop, Prefix (s i) q := by
  constructor
  · intro hx q hq
    apply prefix_below h hs hx hq
    rcases hq.eq_or_lt with rfl|hl
    · rw [threshold_two];norm_num
    exact (threshold_bounds hl).1
  intro hh
  exact (floor_iff h hs).mpr fun q hq => (hh q hq).mono fun _ he => he.unblocked hq

theorem floor_of_record (h : Five) {s : ℕ → ℕ} (hs : Tendsto s atTop atTop)
    (hw : ∀ᶠ i in atTop, weakRecord (s i)) :
    Tendsto (fun i => Z 2 (s i)) atTop (𝓝 (1/2)) := by
  obtain ⟨N,hN⟩ := range_law h
  apply (floor_iff h hs).mpr
  intro q hq
  filter_upwards [hw,hs.eventually (eventually_ge_atTop (N+7))] with i hi ht
  have h₁ := (hN (s i) 2 (by omega) (by decide) (by omega)).by_record hi
  have hf := Nat.le_mul_of_pos_left (s i) (show 0<q by omega)
  have h₂ := (hN (s i) q (by omega) (by omega) (by omega)).by_record hi
  unfold optimalLayer at h₁ h₂
  unfold blocked
  omega

theorem weak_prefix (h : Five) (hq : 2≤q) :
    ∀ᶠ t in atTop, weakRecord t → Prefix t q := by
  by_contra! hb
  obtain ⟨s,hs,hw⟩ := frequently_iff_seq_forall.mp hb
  have he := floor_of_record h hs (Eventually.of_forall fun i => (hw i).1)
  obtain ⟨i,hi⟩ := ((floor_iff_prefix h hs).mp he q hq).exists
  exact (hw i).2 hi

end Directions.BandGap.Lift.Drop.Joint
