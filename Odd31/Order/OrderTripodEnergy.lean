/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Order.OrderCubic
public import Odd31.Order.OrderPalette

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace OrderTypes

open Atlas

namespace Cubic

open ShortAsym System.TripodOrder

def axisValue : Radius → Z
  | .one => ⟨1,0,0⟩
  | .big => ⟨0,0,1⟩
  | .back => ⟨0,-1,0⟩
  | .far => ⟨-1,0,-1⟩

theorem axisValue_eval (j : Radius) : (axisValue j).eval = j.val (h*h) h := by
  cases j <;> simp [axisValue,Z.eval,Radius.val] <;> ring_nf
  rw [Z.cube]
  ring

def coord : Mark → Z × Z
  | none => (⟨0,0,0⟩,⟨0,0,0⟩)
  | some (.a,j) => (axisValue j,⟨0,0,0⟩)
  | some (.b,j) => (⟨0,0,0⟩,(axisValue j).neg)
  | some (.c,j) => ((axisValue j).neg,axisValue j)

theorem coord_eval (x : Mark) :
    (coord x).1.eval = (place (h*h) h x).re ∧ (coord x).2.eval = (place (h*h) h x).im := by
  have he : Z.eval ⟨0,0,0⟩ = 0 := by simp [Z.eval]
  rcases x with _|⟨i,j⟩
  · simp [coord,he,place]
  cases i <;> simp [coord,he,place,Axis.val,Z.neg_eval,axisValue_eval]

def delta (a b c d : Mark) : Z :=
  (((coord b).1.sub (coord a).1).mul ((coord d).2.sub (coord c).2)).sub
    (((coord b).2.sub (coord a).2).mul ((coord d).1.sub (coord c).1))

theorem delta_eval (a b c d : Mark) :
    (delta a b c d).eval = det (place (h*h) h b - place (h*h) h a)
      (place (h*h) h d - place (h*h) h c) := by
  simp only [delta,Z.sub_eval,Z.mul_eval,(coord_eval _).1,(coord_eval _).2,
    det,Complex.sub_re,Complex.sub_im]


deriving instance DecidableEq for System.TripodOrder.Axis
deriving instance DecidableEq for System.TripodOrder.Radius

def binary (a b : Mark) (w : Mark × Mark) : Bool := (delta a b w.1 w.2).zero

def allSafe (W : List (Mark × Mark)) : Bool :=
  marks.all fun a => marks.all fun b => W.all fun w => (delta a b w.1 w.2).safe

theorem sound {W : List (Mark × Mark)} (hs : allSafe W = true) :
    Palette.Tests marks (place (h*h) h) W binary := by
  intro a ha b hb w hw
  simp only [allSafe,List.all_eq_true] at hs
  rw [binary,Z.zero_iff (hs a ha b hb w hw),delta_eval]

theorem mass_eq (J : List (ℕ × ℕ)) (T : List (List ℕ)) (hw : Palette.good marks
    (Palette.pick marks J) = true) (hs : allSafe (Palette.pick marks J) = true)
    (he : Palette.table marks (Palette.pick marks J) binary = T)
    (hb : Palette.bounded J.length T = true) :
    Palette.mass T = energy (Tripod.shape (h*h) h) := by
  apply Palette.mass_eq (enumerate cubic.2.2) hw (sound hs) he
  simpa only [Palette.pick,List.length_map] using hb

end Cubic

end OrderTypes

end Directions.Critical
