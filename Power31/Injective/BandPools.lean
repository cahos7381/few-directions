/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Injective.BandKit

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

theorem FrameTime.wide {D : Kit x L} (h : D.Stage n) :
    D.FrameTime n 0 n := by
  rw [FrameTime,abs_of_pos h.pos,abs_zero]
  exact ⟨le_rfl,le_mul_of_one_le_left h.pos.le (by linarith only [D.min_square]),
    by linarith only [h.pos]⟩

theorem centered (h : D.Stage n) (hl : 1 ≤ S) (hu : S ≤ (windowScale D.g)^2) :
    D.FrameTime n (-D.c*(S*n)) (S*n) := by
  have ht : 0 < S*n := mul_pos (one_pos.trans_le hl) h.pos
  rw [FrameTime,abs_mul (-D.c),abs_neg,abs_of_pos ht]
  exact ⟨le_mul_of_one_le_left h.pos.le hl,mul_le_mul_of_nonneg_right
    (by linarith only [hu,D.min_square]) h.pos.le,
    mul_le_mul_of_nonneg_right (by linarith only [D.centers.scale.center]) ht.le⟩

theorem center (h : D.Stage n) :
    D.FrameTime n (-D.c*(windowScale D.g*n)) (windowScale D.g*n) :=
  centered h D.min_window (by nlinarith only [D.min_window])

theorem wider (h : D.Stage n) :
    D.FrameTime n (-D.c*(windowScale D.g^2*n)) (windowScale D.g^2*n) :=
  centered h D.min_square le_rfl

theorem bounded (p : people x L) : |along x L p| ≤ 1 := (along_lt ..).le

theorem speed_diff (p q : people x L) : |along x L p-along x L q| ≤ 2 :=
  (abs_sub ..).trans (by linarith only [bounded p,bounded q])

theorem height_small {u y : ℝ} (hu : NearArc D.c D.g u y) : |y| ≤ 2 := by
  have hh := D.centers.scale.center
  have hk : |u-D.c| ≤ 2 := (abs_sub ..).trans (by linarith only [hu.1,hh])
  have hd := hu.2
  unfold anchorArc at hd
  have hf : (u-D.c)^2 ≤ 4 := by nlinarith only [abs_le.mp hk]
  exact abs_le.mpr (by constructor <;> linarith only [abs_le.mp hu.1,abs_le.mp hd, abs_le.mp hk,hf,sq_nonneg (u-D.c),D.centers.scale.square,D.centers.scale.small])

structure Pools (D : Kit x L) (n : ℕ) (Z S : ℝ)
    (sets : Fin 6 → Finset (people x L)) : Prop where
  size : ∀ i, 90*D.width n ≤ (sets i).card
  good : ∀ i, ∀ a ∈ sets i, D.Good n a
  box : ∀ i, ∀ a ∈ sets i,
    InBox D.c D.g (D.w i) (along x L a) (display (high x L) Z S a)

theorem box_range (hs : S ≠ 0) {i : Fin 6}
    (hp : InBox D.c D.g (D.w i) (along x L p) (display (high x L) Z S p)) :
    |high x L p-Z| ≤ 2*|S| := by
  have hh := height_small (D:=D) (D.centers.near (bounded _) hp)
  rwa [display,abs_div,div_le_iff₀ (abs_pos.mpr hs)] at hh

theorem pools (h : D.Stage n) (ht : D.FrameTime n Z S) :
    ∃ C, Pools D n Z S C := by
  obtain ⟨C,hC⟩ := D.boxes Z S (h.scale.trans_le ht.1) ht.2.2
  let F := fun i => C i \ D.discards n
  refine ⟨F,?_,?_,?_⟩
  · intro i
    have hh : 100*D.width n < (C i).card := by
      exact_mod_cast (h.large ht).trans_le (hC i).1
    have hf := h.few_bad
    have hs : (C i).card - (D.discards n).card ≤ (F i).card := le_card_sdiff _ _
    omega
  · intro i a ha
    obtain ⟨ha,hb⟩ := mem_sdiff.mp ha
    refine ⟨h.high_mem ?_,hb⟩
    have hh := box_range (D:=D) (ht.nonzero h) ((hC i).2 a ha)
    have he : |high x L a| ≤ 10*|S| := by
      have hv := abs_add_le (high x L a-Z) Z
      rw [sub_add_cancel] at hv
      linarith only [hh,ht.2.2,hv]
    unfold radius region
    linarith only [he,ht.2.1,mul_nonneg (sq_nonneg (windowScale D.g)) h.pos.le]
  exact fun i a ha => (hC i).2 a (mem_sdiff.mp ha).1

end Kit

end Bands
end Drawing
end Directions.BandGap.Lift.Rank.Wild
