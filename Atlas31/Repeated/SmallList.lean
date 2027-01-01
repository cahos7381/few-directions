/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Geometry.CriticalModels

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

open Complex

/-- A single geometric progression of points on one ray. -/
def powerRow (q : ℝ) (n : ℕ) (p : ℂ) : List ℂ :=
  (List.range n).map fun k => q^k • p

/-- Three rays in the frame of the first two nearest points. -/
def threeRows (q : ℝ) (m n : ℕ) (r t : ℝ) : List (List ℂ) :=
  [powerRow q m 1,powerRow q n I,powerRow q n ⟨-r,t⟩]

/-- Four double rays. The parameters in the catalogue satisfy ab=2. -/
def fourRows (q a b : ℝ) : List (List ℂ) :=
  [powerRow q 2 1,powerRow q 2 I,powerRow q 2 ⟨-1,a⟩,powerRow q 2 ⟨-b,1⟩]

/-- Five triple rays. The catalogue uses the positive golden ratio. -/
def fiveRows (q : ℝ) : List (List ℂ) :=
  [powerRow q 3 1,powerRow q 3 I,powerRow q 3 ⟨-1,q⟩,powerRow q 3 ⟨-q,q⟩,
    powerRow q 3 ⟨-q,1⟩]

def fanGold : ℝ := (1 + Real.sqrt 5)/2

def fanSilver : ℝ := 1 + Real.sqrt 2

/-- Representatives for the symmetric case with at least three central lines
and all occupied open rays multiple. Each inner list is one positive ray. -/
def twelve : List (List (List ℂ)) :=
  [threeRows 2 2 2 1 1,
   fourRows 2 1 2,
   threeRows fanSilver 2 2 1 (fanSilver-1),
   fourRows fanSilver (fanSilver-1) (fanSilver-1),
   threeRows fanGold 2 2 1 1,
   threeRows fanGold 3 2 1 1,
   threeRows fanGold 2 3 1 1,
   threeRows fanGold 3 3 1 1,
   threeRows fanGold 3 2 fanGold 1,
   threeRows fanGold 4 2 fanGold 1,
   threeRows fanGold 2 3 fanGold⁻¹ 1,
   fiveRows fanGold]

theorem twelve_length : twelve.length = 12 := rfl

theorem fanGold_unique {q : ℝ} (hq : 1 < q) (he : q^2=q+1) : q = fanGold := by
  have h : Real.sqrt 5 = 2*q-1 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by linarith)).mpr (by linarith)
  rw [fanGold,h]
  ring

theorem fanSilver_unique {q : ℝ} (hq : 1 < q) (he : q^2=2*q+1) : q = fanSilver := by
  have h : Real.sqrt 2 = q-1 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by linarith)).mpr (by linarith)
  rw [fanSilver,h]
  ring

end Directions.Critical
