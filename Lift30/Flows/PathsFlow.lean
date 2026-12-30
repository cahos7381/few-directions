/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.PathsCompact

/-!
# Recovering a continuous rank flow from the compact displacement array
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank

open MeasureTheory Topology Function Average
namespace Paths

variable {K : Type*}

instance inhabited_tracks : Nonempty Tracks := by
  let z : Record := fun _ j => ⟨0, mem_Icc.mpr ⟨neg_nonpos.mpr (abs_nonneg j),abs_nonneg _⟩⟩
  exact ⟨z,by intro w t j; change (0:ℤ) = 0 + 0; simp⟩

def time (K : Type*) : Axis (World K) where
  move t := shift (t,0)
  zero x := shift_zero x
  add i j x := by rw [shift_shift]; simp

def space (K : Type*) : Axis (World K) where
  move k := shift (0,k)
  zero x := shift_zero x
  add i j x := by rw [shift_shift]; simp

theorem commute (K : Type*) : (time K).Commutes (space K) := by
  intro i j x
  simp only [time, space, shift_shift, add_comm (i, (0:ℤ))]

def position (x : World K) (j i : ℤ) : ℤ := i + disp x.1.1 (0,i) j

theorem initial (x : World K) (i : ℤ) : position x 0 i = i := by simp [position]

theorem spatial (x : World K) (k j i : ℤ) :
    position (shift (0,k) x) j i = position x j (i+k) - k := by
  change i + disp x.1.1 ((0,k)+(0,i)) j = _
  rw [position, show ((0,k)+(0,i) : Tail.Window) = (0,i+k) by ext <;> simp [add_comm]]
  omega

theorem temporal (x : World K) (k j i : ℤ) :
    position (shift (k,0) x) j (position x k i) = position x (k+j) i := by
  change position x k i + disp x.1.1 ((k,0)+(0,position x k i)) j = _
  have he : ((k,0)+(0,position x k i) : Tail.Window) =
      (0,i) + (k,disp x.1.1 (0,i) k) := by ext <;> simp [position]
  rw [he, position, position, x.1.2 (0,i) k j, add_assoc]

theorem bij (x : World K) (j : ℤ) : Bijective (position x j) := by
  refine bijective_iff_has_inverse.mpr ⟨position (shift (j,0) x) (-j), ?_, ?_⟩
  · intro i
    rw [temporal, add_neg_cancel, initial]
  intro i
  have h := temporal (shift (j,0) x) (-j) j i
  rw [shift_shift, show ((-j,0)+(j,0) : Tail.Window) = 0 by ext <;> simp,
    shift_zero, neg_add_cancel, initial] at h
  exact h

def flow (K : Type*) : Flow (World K) where
  time := time K
  space := space K
  comm := commute K
  rank := position
  initial := initial
  local_step x i := by
    rw [position, add_sub_cancel_left]
    simpa using bound x.1.1 (0,i) 1
  bij := bij
  spatial := spatial
  temporal := temporal

theorem root_eq (x : World K) (t a : ℤ) : (flow K).root x t a = shift (t,a) x := by
  change shift (0,a) (shift (t,0) x) = _
  rw [shift_shift]
  simp

theorem continuous_rank [TopologicalSpace K] (j i : ℤ) :
    Continuous (fun x : World K => (flow K).rank x j i) :=
  continuous_const.add <|
    (continuous_disp (0,i) j).comp (continuous_subtypeVal.comp continuous_fst)

theorem continuous_mark [TopologicalSpace K] (w : Tail.Window) :
    Continuous (fun x : World K => x.2 w) :=
  (continuous_apply w).comp continuous_snd

theorem stationary [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    {μ : Measure (World K)} (h : ∀ w, MeasurePreserving (shift w) μ μ) :
    (flow K).Stationary μ :=
  ⟨fun j => h (j,0), fun i => h (0,i), fun j i => (continuous_rank j i).measurable⟩

end Paths

end Directions.BandGap.Lift.Rank
