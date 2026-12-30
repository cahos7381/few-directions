/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.StairGeneral
/-!
# All open steps, jump intervals, and arithmetic progressions in general position
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical Topology

namespace Directions.BandGap.Lift.Rank.Projection.Exclusion

open Arithmetic Arithmetic.Stair
variable {α x : ℝ} {k Q : ℕ}

theorem laws (h : Exclusion) (ha : 1 ≤ α) (hb : α < 2) :
    Law (sequence FieldCount α) α ∧ Law (sequence FrameCount α) α := by
  obtain ⟨N,hN⟩ := h.reduces hb
  rw [Law,Law,← eventually_and]
  filter_upwards [enough ha hb,eventually_ge_atTop (N+1)] with n hm hn
  have hr := hN n _ (by omega) (ceiling ha)
  exact ⟨(solve inclField hr.field (by omega) (fit ha) hm).2,
    (solve inclFrame hr (by omega) (fit ha) hm).2⟩

theorem staircase (h : Exclusion) (hk : 0 < k) (ha : edge k < α) (hb : α < edge (k+1)) :
    Tendsto (scaledDegree α) atTop (𝓝 (level k)) ∧
      Tendsto (scaled (sequence FrameCount α)) atTop (𝓝 (level k)) := by
  obtain ⟨hf,hw⟩ := h.laws ((edge_one hk).trans ha.le) (hb.trans (edge_less (by omega)))
  exact ⟨hf.step hk ha hb,hw.step hk ha hb⟩

theorem cluster (h : Exclusion) (hk : 0 < k) :
    (MapClusterPt x atTop (scaledDegree (edge (k+1))) ↔
      x ∈ Set.Icc (level (k+1)) (level k)) ∧
    (MapClusterPt x atTop (scaled (sequence FrameCount (edge (k+1)))) ↔
      x ∈ Set.Icc (level (k+1)) (level k)) := by
  obtain ⟨hf,hw⟩ := h.laws (edge_one (by omega : 0<k+1)) (edge_less (by omega))
  exact ⟨hf.cluster hk,hw.cluster hk⟩

theorem progression (h : Exclusion) (hk : 0 < k) (hQ : 0 < Q) (b : ℕ) :
    (MapClusterPt x atTop (atJump k Q b (sequence FieldCount (edge (k+1)))) ↔
      x ∈ Set.Icc (min (level k) (Stair.base (k+1) Q b)) (level k)) ∧
    (MapClusterPt x atTop (atJump k Q b (sequence FrameCount (edge (k+1)))) ↔
      x ∈ Set.Icc (min (level k) (Stair.base (k+1) Q b)) (level k)) := by
  obtain ⟨hf,hw⟩ := h.laws (edge_one (by omega : 0<k+1)) (edge_less (by omega))
  exact ⟨hf.progression hk hQ b,hw.progression hk hQ b⟩

theorem off_jump (h : Exclusion) (hk : 0 < k)
    {u : ℕ → ℕ} (hu : Tendsto u atTop atTop) (hs : ∀ᶠ j in atTop, ¬ (k+1) ∣ u j) :
    Tendsto (fun j => scaledDegree (edge (k+1)) (u j)) atTop (𝓝 (level k)) ∧
      Tendsto (fun j => scaled (sequence FrameCount (edge (k+1))) (u j)) atTop
        (𝓝 (level k)) := by
  obtain ⟨hf,hw⟩ := h.laws (edge_one (by omega : 0<k+1)) (edge_less (by omega))
  exact ⟨hf.offStep hk hu hs,hw.offStep hk hu hs⟩

theorem second_step (h : Exclusion) (ha : 3/2 < α) (hb : α < 5/3) :
    Tendsto (scaledDegree α) atTop (𝓝 (Real.exp (-Real.eulerMascheroniConstant)/4)) := by
  have he : edge 2 < α := by norm_num [edge];linarith
  have hh : α < edge (2+1) := by norm_num [edge];linarith
  simpa only [level_eq,Nat.cast_ofNat,show (2:ℝ)*2 = 4 by norm_num] using
    (h.staircase (by decide : 0<2) he hh).1

end Directions.BandGap.Lift.Rank.Projection.Exclusion
