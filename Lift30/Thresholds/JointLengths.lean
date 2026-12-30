/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.JointFloor
/-!
# Necessary and sufficient condition for arbitrary first-failure schedules
-/

@[expose] public section
noncomputable section
open Filter
open scoped Classical Topology

namespace Directions.BandGap.Lift.Drop.Joint

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n M t k j q p Q b : ℕ} {x y α : ℝ} {f : ℕ → ℕ}

/-- Exact success through q, with strict saving at q+1, is possible at every
height in the closed interval between its two thresholds. -/
theorem available (h : Five) (hq : 2≤q)
    (hx : x ∈ Set.Icc (threshold (q+1)) (threshold q)) :
    along (fun t => stops t q) x := by
  rcases hx.1.eq_or_lt with hh|hlo
  · rw [←hh]
    simpa only [Nat.add_sub_cancel] using (consecutive h (show 3≤q+1 by omega)).2
  rcases hx.2.eq_or_lt with hh|hhi
  · rw [hh]
    rcases hq.eq_or_lt with rfl|hq
    · apply (two_layer_boundary h).1.strengthen
      intro s hs hs'
      filter_upwards [blocked_above h hs.tendsto_atTop hs' (by decide : 2≤3)
        (threshold_strict le_rfl (by decide))] with i hi
      exact fun hp => ⟨hp,hi⟩
    exact (consecutive h hq).1
  have he : x∈Set.Icc (1/2:ℝ) 1 := by
    refine ⟨((threshold_bounds (by omega : 3≤q+1)).1.trans hlo).le,?_⟩
    rcases hq.eq_or_lt with rfl|hq
    · rw [threshold_two] at hhi;exact hhi.le
    exact (hhi.trans (threshold_bounds hq).2).le
  obtain ⟨s,hs,hy⟩ := first_limit.mpr he
  have hv : along (fun _ => True) x := ⟨s,hs,hy,fun _ => trivial⟩
  apply hv.strengthen
  intro v hv hx'
  filter_upwards [prefix_below h hv.tendsto_atTop hx' hq hhi,
    blocked_above h hv.tendsto_atTop hx' (by omega) hlo] with i hi hi'
  exact fun _ => ⟨hi,hi'⟩

/-- Distance to each of the moving closed intervals tends to zero. -/
def Fits (r : ℕ → ℕ) (x : ℝ) : Prop :=
  ∀ ε : ℝ, 0<ε → ∀ᶠ i in atTop, x-ε < threshold (r i) ∧ threshold (r i+1) < x+ε

theorem Fits.construct (h : Five) {r : ℕ → ℕ} (hr : ∀ i, 2≤r i)
    (hf : Fits r x) (lower : ℕ → ℕ) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ Tendsto (fun i => Z 2 (s i)) atTop (𝓝 x) ∧
      ∀ i, lower i < s i ∧ stops (s i) (r i) := by
  let a := fun i => max (threshold (r i+1)) (min x (threshold (r i)))
  have ha : Tendsto a atTop (𝓝 x) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hf _ hε] with i hi
    rw [Real.dist_eq,abs_lt]
    have he : x-ε < a i :=
      lt_of_lt_of_le (lt_min (sub_lt_self x hε) hi.1) (le_max_right ..)
    have he' : a i < x+ε :=
      max_lt hi.2 ((min_le_left ..).trans_lt (lt_add_of_pos_right _ hε))
    constructor <;> linarith
  refine schedule (P:=fun i t => stops t (r i)) ha ?_ lower
  intro i
  exact available h (hr i) ⟨le_max_left ..,max_le
    (threshold_strict (hr i) (by omega)).le (min_le_right ..)⟩

theorem fits_of_last (h : Five) {s r : ℕ → ℕ} (hr : ∀ i, 2≤r i)
    (hs : StrictMono s) (hx : Tendsto (fun i => Z 2 (s i)) atTop (𝓝 x))
    (hh : ∀ i q, Prefix (s i) q ↔ q≤r i) : Fits r x := by
  have hmin := (first_limit.mp ⟨s,hs,hx⟩).1
  have hu : ∀ᶠ i in atTop, x≤threshold (r i) := by
    by_cases he : ∃ q, 2≤q ∧ threshold q < x
    · obtain ⟨hq,hq'⟩ := Nat.find_spec he
      filter_upwards [blocked_above h hs.tendsto_atTop hx hq hq'] with i hi
      by_contra! hv
      have hp := Nat.find_min' he ⟨hr i,hv⟩
      exact ((hh i _).mpr hp).unblocked hq hi
    exact Eventually.of_forall fun i => not_lt.mp fun h' => he ⟨_,hr i,h'⟩
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp (threshold_limit.eventually
    (gt_mem_nhds (hmin.trans_lt (lt_add_of_pos_right x hε))))
  have hb : ∀ᶠ i in atTop, ∀ q∈Finset.range N, 2≤q → x<threshold q → Prefix (s i) q := by
    rw [eventually_all_finset]
    intro q _
    by_cases he : 2≤q ∧ x<threshold q
    · exact (prefix_below h hs.tendsto_atTop hx he.1 he.2).mono fun _ hi _ _ => hi
    exact Eventually.of_forall fun _ _ _ => (he ⟨by assumption,by assumption⟩).elim
  filter_upwards [hu,hb] with i hi hi'
  refine ⟨(sub_lt_self x hε).trans_le hi,?_⟩
  by_contra! h'
  have he : r i+1 < N := lt_of_not_ge fun h'' => h'.not_gt (hN _ h'')
  have hr' := hr i
  have hp := hi' (r i+1) (Finset.mem_range.mpr he) (by omega)
    ((lt_add_of_pos_right x hε).trans_le h')
  exact (Nat.not_succ_le_self _) ((hh i _).mp hp)

/-- A complete characterization, with any prescribed lower growth bound. -/
theorem first_failure_iff (h : Five) {r : ℕ → ℕ} (hr : ∀ i, 2≤r i) (lower : ℕ → ℕ) :
    (∃ s : ℕ → ℕ, StrictMono s ∧ Tendsto (fun i => Z 2 (s i)) atTop (𝓝 x) ∧
      ∀ i, lower i < s i ∧ stops (s i) (r i)) ↔ Fits r x := by
  refine ⟨?_,fun hf => hf.construct h hr lower⟩
  rintro ⟨s,hs,hx,hh⟩
  exact fits_of_last h hr hs hx (fun i => (hh i).2.exact (by have := hr i;omega))

theorem last_iff (h : Five) {r : ℕ → ℕ} (hr : ∀ i, 2≤r i) (lower : ℕ → ℕ) :
    (∃ s : ℕ → ℕ, StrictMono s ∧ Tendsto (fun i => Z 2 (s i)) atTop (𝓝 x) ∧
      ∀ i, lower i < s i ∧ ∀ q, Prefix (s i) q ↔ q≤r i) ↔ Fits r x := by
  constructor
  · rintro ⟨s,hs,hx,hh⟩
    exact fits_of_last h hr hs hx (fun i => (hh i).2)
  intro hf
  obtain ⟨s,hs,hx,hh⟩ := hf.construct h hr lower
  exact ⟨s,hs,hx,fun i => ⟨(hh i).1,(hh i).2.exact (by have := hr i;omega)⟩⟩

theorem interval_iff (h : Five) (hq : 2≤q) : along (fun t => stops t q) x ↔
    x ∈ Set.Icc (threshold (q+1)) (threshold q) := by
  refine ⟨?_,available h hq⟩
  rintro ⟨s,hs,hx,hh⟩
  constructor
  · by_contra! h'
    obtain ⟨i,hi⟩ := (prefix_below h hs.tendsto_atTop hx (by omega) h').exists
    exact hi.unblocked (by omega) (hh i).2
  by_contra! h'
  obtain ⟨i,hi⟩ := (blocked_above h hs.tendsto_atTop hx hq h').exists
  exact (hh i).1.unblocked hq hi

end Directions.BandGap.Lift.Drop.Joint
