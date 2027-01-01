/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Injective.WalkLaw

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
namespace Walking

variable {L M : ℝ}

abbrev Paint := Fin 7 → Second.Bounded 2

def pack (a z q r s b h : ℝ) : Paint :=
  fun i => Second.clip 2 (![a,z,q,r,s,b,h] i)

abbrev Tint (B : ℝ) := Sensor B × Base × Paint
abbrev Scene (B : ℝ) := Paths.World (Tint B)
abbrev move (B : ℝ) := Paths.flow (Tint B)

set_option synthInstance.maxSize 4096 in
instance scene_borel (B : ℝ) : BorelSpace (Scene B) := by infer_instance

instance scene_metric (B : ℝ) : MetricSpace (Scene B) :=
  TopologicalSpace.metrizableSpaceMetric (Scene B)

variable {y : Scene B}

def ground (y : Scene B) : State B := (y.1,fun w => (y.2 w).1)
def badge (y : Scene B) (w : Tail.Window) : Base := (y.2 w).2.1
def hue (y : Scene B) (w : Tail.Window) (i : Fin 7) : ℝ := (y.2 w).2.2 i
def seen (y : Scene B) : Saved B := (ground y,badge y 0)

theorem ground_cont : Continuous (ground (B:=B)) :=
  continuous_fst.prodMk (continuous_pi fun w => (Paths.continuous_mark w).fst)

theorem badge_cont (w : Tail.Window) :
    Continuous (fun y : Scene B => badge y w) :=
  (Paths.continuous_mark w).snd.fst

theorem hue_cont (w : Tail.Window) (i : Fin 7) :
    Continuous (fun y : Scene B => hue y w i) :=
  continuous_subtypeVal.comp ((continuous_apply i).comp (Paths.continuous_mark w).snd.snd)

theorem seen_cont : Continuous (seen (B:=B)) := ground_cont.prodMk (badge_cont _)

def view (B : ℝ) : C(Scene B,Saved B) := ⟨seen,seen_cont⟩

theorem ground_shift (y : Scene B) (w : Tail.Window) :
    ground (Paths.shift w y) = Paths.shift w (ground y) := rfl

theorem ground_root (y : Scene B) (j i : ℤ) :
    ground ((move B).root y j i) = (system B).root (ground y) j i := rfl

theorem ground_space (y : Scene B) (i : ℤ) :
    ground ((move B).space.move i y) = (system B).space.move i (ground y) := rfl

theorem badge_shift (y : Scene B) (w u : Tail.Window) :
    badge (Paths.shift w y) u = badge y (w+u) := rfl

theorem hue_shift (y : Scene B) (w u : Tail.Window) (i : Fin 7) :
    hue (Paths.shift w y) u i = hue y (w+u) i := rfl

theorem badge_root (y : Scene B) (j i : ℤ) :
    badge ((move B).root y j i) 0 = badge y (j,i) := by
  rw [Paths.root_eq,badge_shift,add_zero]

theorem hue_root (y : Scene B) (j i : ℤ) (k : Fin 7) :
    hue ((move B).root y j i) 0 k = hue y (j,i) k := by
  rw [Paths.root_eq,hue_shift,add_zero]

def decorate (L : ℝ) (x : State B) (v : Tail.Window → Paint) : Scene B :=
  (x.1, fun w => (x.2 w,notice L ((system B).root x w.1 w.2),v w))

theorem decorated (x : State B) (L : ℝ) (v : Tail.Window → Paint) (j i : ℤ) :
    seen ((move B).root (decorate L x v) j i) = save L ((system B).root x j i) := by
  rw [seen,badge_root,ground_root]
  rfl

theorem root_rank (x : State B) (L : ℝ) (v : Tail.Window → Paint) (j i t k : ℤ) :
    (move B).rank ((move B).root (decorate L x v) j i) t k =
      (system B).rank ((system B).root x j i) t k := rfl

end Walking
end Drawing
end Directions.BandGap.Lift.Rank.Wild
