/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.WildGraphs

/-!
# Translations of partial tracks and the measurable flow
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average
namespace Paths

abbrev World (K : Type*) := Record × (Tail.Window → K)

variable {K : Type*}

def translate (a : Tail.Window) (b : Record) : Record := fun w => b (a+w)

theorem valid_translate {b : Record} (hb : Valid b) (a : Tail.Window) :
    Valid (translate a b) := by
  refine ⟨⟨fun w => hb.1.1 (a+w), fun w j => hb.1.2.1 (a+w) j, ?_⟩,
    fun w => hb.2 (a+w)⟩
  intro w t k j l h₁ h₂
  change hit b (a+(w+(t,k))) j l at h₂
  rw [← add_assoc] at h₂
  exact hb.1.2.2 _ _ _ _ _ h₁ h₂

theorem valid_iff (a : Tail.Window) (b : Record) : Valid (translate a b) ↔ Valid b := by
  refine ⟨fun h => ?_,fun h => valid_translate h a⟩
  have he : translate (-a) (translate a b) = b := by
    funext w
    simp [translate]
  exact he ▸ valid_translate h (-a)

theorem disp_translate (a : Tail.Window) (b : Record) (w : Tail.Window) (j : ℤ) :
    disp (translate a b) w j = disp b (a+w) j := by
  by_cases h : Valid b
  · exact (disp_iff (valid_translate h a) _ _ _).mpr (spec h (a+w) j)
  simp [disp,valid_iff,h]

def shift (a : Tail.Window) (x : World K) : World K :=
  (translate a x.1, fun w => x.2 (a+w))

@[simp] theorem shift_zero (x : World K) : shift 0 x = x := by
  ext w <;> simp [shift,translate]

theorem shift_shift (a b : Tail.Window) (x : World K) :
    shift a (shift b x) = shift (a+b) x := by
  have h (w : Tail.Window) : b+(a+w) = a+b+w := by rw [← add_assoc,add_comm a b]
  exact Prod.ext (funext fun w => congrArg x.1 (h w)) (funext fun w => congrArg x.2 (h w))

theorem continuous_shift [TopologicalSpace K] (a : Tail.Window) :
    Continuous (shift (K := K) a) :=
  (continuous_pi fun w => (continuous_apply (a+w)).comp continuous_fst).prodMk
    (continuous_pi fun w => (continuous_apply (a+w)).comp continuous_snd)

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

def position (x : World K) (j i : ℤ) : ℤ := i + disp x.1 (0,i) j

theorem initial (x : World K) (i : ℤ) : position x 0 i = i := by simp [position]

theorem spatial (x : World K) (k j i : ℤ) :
    position (shift (0,k) x) j i = position x j (i+k) - k := by
  change i + disp (translate (0,k) x.1) (0,i) j = _
  rw [disp_translate]
  rw [position, show ((0,k)+(0,i) : Tail.Window) = (0,i+k) by ext <;> simp [add_comm]]
  omega

theorem temporal (x : World K) (k j i : ℤ) :
    position (shift (k,0) x) j (position x k i) = position x (k+j) i := by
  change position x k i + disp (translate (k,0) x.1) (0,position x k i) j = _
  rw [disp_translate]
  have he : ((k,0)+(0,position x k i) : Tail.Window) =
      (0,i) + (k,disp x.1 (0,i) k) := by ext <;> simp [position]
  rw [he, position, position, compose x.1 (0,i) k j, add_assoc]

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
  bij := bij
  spatial := spatial
  temporal := temporal

theorem root_eq (x : World K) (t a : ℤ) : (flow K).root x t a = shift (t,a) x := by
  change shift (0,a) (shift (t,0) x) = _
  rw [shift_shift]
  simp

theorem measurable_rank [MeasurableSpace K] (j i : ℤ) :
    Measurable (fun x : World K => (flow K).rank x j i) :=
  measurable_const.add ((measurable_disp (0,i) j).comp measurable_fst)

theorem continuous_mark [TopologicalSpace K] (w : Tail.Window) :
    Continuous (fun x : World K => x.2 w) :=
  (continuous_apply w).comp continuous_snd

theorem stationary [MeasurableSpace K] {μ : Measure (World K)}
    (h : ∀ w, MeasurePreserving (shift w) μ μ) : (flow K).Stationary μ :=
  ⟨fun j => h (j,0),fun i => h (0,i),fun j i => measurable_rank j i⟩

end Paths

end Directions.BandGap.Lift.Rank.Wild
