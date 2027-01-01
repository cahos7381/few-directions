/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Injective.WalkOrigin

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
open Rich.Witness

namespace Bands
variable {L : ℝ} {d m n K : ℕ} {J : Finset ℤ}
  {a b : labels x L} {p q r : people x L} {P : Finset (people x L)}

variable {Z S : ℝ}

namespace Kit
variable {D : Kit x L} {n : ℕ}

variable {W : Set (labels x L)} {Y : Set (people x L)} {C : Fin 6 → Finset (people x L)}
  {i₀ i₁ i₂ : Fin 6} {f : Fin 6 → people x L}

variable {A U : people x L → ℝ} {c : labels x L → ℝ} {H R : ℝ}

variable {δ ε : ℝ}

attribute [local irreducible] velocity
namespace Packet
variable {F : Packet D} {π : ProbabilityMeasure MacroPoint}

open Walking
variable {j k i t a₀ : ℤ} {y : Scene B} {ν : ProbabilityMeasure (Scene B)}

def amp (F : Packet D) (n : ℕ) (i : ℤ) :=
  if hi : i ∈ people x L then F.A n ⟨i,hi⟩ else 0

def topMark (F : Packet D) (n : ℕ) (i : ℤ) :=
  if hi : i ∈ people x L then F.U n ⟨i,hi⟩ else 0

def speedMark (F : Packet D) (n : ℕ) (j : ℤ) :=
  if hj : j ∈ labels x L then F.c n ⟨j,hj⟩ else 0

def factor (F : Packet D) (n : ℕ) (j : ℤ) :=
  if j ∈ labels x L then Second.weight (F.speedMark n j) else 0

def stamp (F : Packet D) (n : ℕ) (j : ℤ) := time x j/F.size n

def levelAt (F : Packet D) (n : ℕ) (j i : ℤ) :=
  F.topMark n i - F.stamp n j * F.amp n i

def mask (F : Packet D) (n : ℕ) (j i : ℤ) :=
  Score.cut (current x j i / F.size n)

def output (F : Packet D) (n : ℕ) (j : ℤ) :=
  Score.weighted L (Walking.center L x) (F.law n) (F.stamp n j) (F.speedMark n j)

def direction (F : Packet D) (n : ℕ) (j : ℤ) :=
  if 0 ≤ F.output n j then (1:ℝ) else -1

def report (F : Packet D) (n : ℕ) (j k : ℤ) :=
  F.factor n j * Score.residue (Walking.signal L ((system B).root x j k))
    (F.levelAt n j (source x j k)) (F.speedMark n j)

def paint (F : Packet D) (n : ℕ) (w : Tail.Window) : Paint :=
  let i := source x w.1 w.2
  pack (squash (F.amp n i)) (squash (F.levelAt n w.1 i)) (F.mask n w.1 i)
    (F.factor n w.1) (F.factor n w.1*F.speedMark n w.1) (F.direction n w.1)
    (F.report n w.1 w.2)

theorem amp_in (F : Packet D) (n : ℕ) (p : people x L) :
    F.amp n p = F.A n p := dite_eq_left p.property

theorem level_in (F : Packet D) (n : ℕ) (j : ℤ) (p : people x L) :
    F.levelAt n j p = F.U n p - F.stamp n j * F.A n p := by
  rw [levelAt,amp_in,topMark,dite_eq_left p.property]

theorem speed_in (F : Packet D) (n : ℕ) (a : labels x L) :
    F.speedMark n a = F.c n a := dite_eq_left a.property

theorem factor_in (F : Packet D) (n : ℕ) (a : labels x L) :
    F.factor n a = Second.weight (F.c n a) := by
  rw [factor,ite_eq_left a.property,speed_in]

theorem report_bound (F : Packet D) (n : ℕ) (j k : ℤ) :
    |F.report n j k| ≤ |F.factor n j| * 2 := by
  rw [report,abs_mul]
  exact mul_le_mul_of_nonneg_left ((Score.residue_bound ..).trans (signal_bound ..))
    (abs_nonneg _)

theorem factor_bound (F : Packet D) (n : ℕ) (j : ℤ) : |F.factor n j| ≤ 1 := by
  rw [factor]
  split
  · exact Second.weight_bound _
  norm_num

theorem product_bound (F : Packet D) (n : ℕ) (j : ℤ) :
    |F.factor n j * F.speedMark n j| ≤ 1 := by
  rw [factor]
  split
  · exact Second.tilt_bound _
  norm_num

theorem direction_bound (F : Packet D) (n : ℕ) (j : ℤ) : |F.direction n j| ≤ 1 := by
  unfold direction
  split <;> norm_num

theorem mask_bound (F : Packet D) (n : ℕ) (j i : ℤ) : |F.mask n j i| ≤ 1 := by
  rw [mask,abs_of_nonneg (Score.cut_nonneg _)]
  exact Score.cut_bound _

end Packet

end Kit

end Bands
end Drawing
end Directions.BandGap.Lift.Rank.Wild
