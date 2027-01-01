/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Geometry.CriticalExterior

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Saturation of every angular gap without a size hypothesis. -/

open Complex
variable {P Q : Finset ℂ} {o p q u v w z : ℂ} {F : PlaneMap}
  {A B D E : Finset ℝ} {x y t s a b c d e : ℝ} {i j k m n r : ℕ}

namespace Front

def mass (P : Finset ℂ) (i : ℕ) := (upper P (value (spokes P) i)).card

def total (P : Finset ℂ) (i : ℕ) := ∑ j ∈ range i, mass P j

def potential (P : Finset ℂ) (i : ℕ) : ℤ :=
  (idx (angles P) (value (spokes P) i):ℤ) - 2 * total P i - mass P i

def last (P : Finset ℂ) := (spokes P).card - 1

theorem total_succ (P : Finset ℂ) (i : ℕ) :
    total P (i+1) = total P i + mass P i := sum_range_succ _ _

variable (h : Front P)
include h

theorem last_succ : last P + 1 = (spokes P).card :=
  Nat.sub_add_cancel (le_of_lt h.many)

theorem last_lt : last P < (spokes P).card := by have := h.last_succ;omega

theorem last_pos : 0 < last P := by have := h.last_succ;have := h.many;omega

theorem angles_bound : (angles P).card + 1 ≤
    2 * (radii P 1).card + 2 * total P (spokes P).card := by
  have hh : P.card ≤ 2 * (radii P 1).card + 2 * total P (spokes P).card + 1 :=
    count_partition h.bal
  rw [angles_exact h.horizontal]
  have := h.crit.count
  omega

theorem local_ge (e : Adjacent P x y) :
    idx (angles P) x + (upper P x).card + (upper P y).card ≤ idx (angles P) y := by
  have := h.inside e.left e.right e.lt
  have := gap_card (h.along e.left) e.lt
  omega

theorem nondecreasing (hij : i ≤ j) (hj : j < (spokes P).card) :
    potential P i ≤ potential P j := by
  induction j,hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    apply (ih (by omega)).trans
    have he := h.local_ge (adjacent_values (i:=j) hj)
    unfold potential
    rw [total_succ]
    unfold mass
    omega

theorem back_to_start : potential P (last P) ≤ potential P 0 := by
  have hu := h.last_lt
  have ht := h.last_pos
  have h₀ : 0 < (spokes P).card := ht.trans hu
  have hx := value_mem h₀
  have hy := value_mem hu
  have he := h.exterior hx hy (value_lt ht hu)
  have hg := idx_add (h.along hy)
  have hb := h.angles_bound
  have hh : total P (spokes P).card = total P (last P) + mass P (last P) := by
    rw [←total_succ,h.last_succ]
  rw [hh] at hb
  unfold potential
  rw [show total P 0 = 0 by simp [total]]
  unfold mass at *
  omega

theorem fixed (hi : i < (spokes P).card) : potential P i = potential P 0 :=
  le_antisymm ((h.nondecreasing (i:=i) (by have := h.last_succ;omega) h.last_lt).trans
    h.back_to_start) (h.nondecreasing (Nat.zero_le i) hi)

theorem closed_rank (e : Adjacent P x y) :
    idx (angles P) x + (upper P x).card + (upper P y).card = idx (angles P) y := by
  have he := (h.fixed (idx_lt e.left)).trans (h.fixed (idx_lt e.right)).symm
  unfold potential at he
  have hh : total P (idx (spokes P) y) = total P (idx (spokes P) x) + mass P (idx (spokes P) x) := by
    rw [e.ranks,total_succ]
  rw [hh] at he
  unfold mass at he
  rw [idx_value e.left,idx_value e.right] at he
  omega

theorem full (e : Adjacent P x y) :
    (gap (angles P) x y).card + 1 = (upper P x).card + (upper P y).card := by
  have := h.closed_rank e
  have := gap_card (h.along e.left) e.lt
  omega

theorem filled (e : Adjacent P x y) :
    Saturated (upper P y) (lower P x) (segment (angles P) x y) := by
  have ht : Ratios (upper P y) (lower P x) (segment (angles P) x y) :=
    ⟨h.up e.right,h.down e.left,fun _ hz => upper_pos hz,fun _ hz => lower_pos hz,
      fun _ hu _ hv => mix_ratio e.lt (mix_chord' hv hu) (lower_pos hv) (upper_pos hu)⟩
  refine ⟨ht,le_antisymm ?_ ht.card⟩
  rw [h.balance,add_comm (upper P y).card,←h.full e]
  exact Nat.add_le_add_right card_image_le _

theorem only (e : Adjacent P x y) (hx : SingleRay P x) (hy : SingleRay P y)
    (hz : a ∈ angles P) (hw : b ∈ angles P) (hl : x < a) (hu : a < y)
    (hl' : x < b) (hu' : b < y) : a = b := by
  have he := h.full e
  rw [hx.card,hy.card] at he
  by_contra hh
  have ht : 1 < (gap (angles P) x y).card := one_lt_card.mpr
    ⟨a,mem_filter.mpr ⟨hz,hl,hu⟩,b,mem_filter.mpr ⟨hw,hl',hu'⟩,hh⟩
  omega

end Front

end Directions.Critical
