/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Injective.Paint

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

theorem paint_amp (F : Packet D) (n : ℕ) (j k : ℤ) :
    (F.paint n (j,k) 0:ℝ) = squash (F.amp n (source x j k)) := by
  change (Second.clip 2 (squash (F.amp n (source x j k))):ℝ) = _
  exact Second.clip_eq ((squash_bound _).le.trans (by norm_num))

theorem paint_level (F : Packet D) (n : ℕ) (j k : ℤ) :
    (F.paint n (j,k) 1:ℝ) = squash (F.levelAt n j (source x j k)) := by
  change (Second.clip 2 (squash (F.levelAt n j (source x j k))):ℝ) = _
  exact Second.clip_eq ((squash_bound _).le.trans (by norm_num))

theorem paint_mask (F : Packet D) (n : ℕ) (j k : ℤ) :
    (F.paint n (j,k) 2:ℝ) = F.mask n j (source x j k) := by
  change (Second.clip 2 (F.mask n j (source x j k)):ℝ) = _
  exact Second.clip_eq ((F.mask_bound ..).trans (by norm_num))

theorem paint_factor (F : Packet D) (n : ℕ) (j k : ℤ) :
    (F.paint n (j,k) 3:ℝ) = F.factor n j := by
  change (Second.clip 2 (F.factor n j):ℝ) = _
  exact Second.clip_eq ((F.factor_bound ..).trans (by norm_num))

theorem paint_product (F : Packet D) (n : ℕ) (j k : ℤ) :
    (F.paint n (j,k) 4:ℝ) = F.factor n j * F.speedMark n j := by
  change (Second.clip 2 (F.factor n j * F.speedMark n j):ℝ) = _
  exact Second.clip_eq ((F.product_bound ..).trans (by norm_num))

theorem paint_direction (F : Packet D) (n : ℕ) (j k : ℤ) :
    (F.paint n (j,k) 5:ℝ) = F.direction n j := by
  change (Second.clip 2 (F.direction n j):ℝ) = _
  exact Second.clip_eq ((F.direction_bound ..).trans (by norm_num))

theorem paint_report (F : Packet D) (n : ℕ) (j k : ℤ) :
    (F.paint n (j,k) 6:ℝ) = F.report n j k := by
  change (Second.clip 2 (F.report n j k):ℝ) = _
  exact Second.clip_eq ((F.report_bound ..).trans
    (by linarith only [F.factor_bound n j]))

theorem paint_entry (F : Packet D) (n : ℕ) (j k : ℤ) :
    entry (F.paint n (j,k)) = F.mask n j (source x j k) * F.direction n j * F.report n j k := by
  rw [entry,paint_mask,paint_direction,paint_report]

theorem entry_inactive (F : Packet D) (n : ℕ) {j : ℤ} (hj : j ∉ labels x L) (k : ℤ) :
    entry (F.paint n (j,k)) = 0 := by
  rw [paint_entry,report,factor,ite_eq_right hj,zero_mul,mul_zero]

end Packet

end Kit

end Bands
end Drawing
end Directions.BandGap.Lift.Rank.Wild
