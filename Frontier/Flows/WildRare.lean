/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.WildColumns

/-!
# Eliminating a sparse family of ordered pairs at every bounded offset
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average
open Wild.Paths Projection.Raw
open Projection (point point_spec point_injective sites live sites_card mem_sites)
namespace Drawing

variable {B : ℝ}

open Wiring
open Projection (spot)

def offsets (L : ℕ) : Finset Tail.Window :=
  Icc (-(L:ℤ)) L ×ˢ Icc (-(L:ℤ)) L

def center (P : Finset ℂ) (d : (ℂ × ℂ) × Tail.Window) : Tail.Window :=
  let j := (tick P d.1.1 d.1.2:ℤ) - (Projection.Raw.first P:ℤ) - d.2.1
  (j,rank P j (spot P (Projection.first P) d.1.1) - d.2.2)

def excluded (P : Finset ℂ) (L : ℕ) (E : Finset (ℂ × ℂ)) :=
  (E ×ˢ offsets L).image (center P)

def Rare (P : ℕ → Finset ℂ) (E : ℕ → ℕ → Finset (ℂ × ℂ)) : Prop :=
  ∀ L q : ℕ, ∀ᶠ n in atTop, q * (E L n).card ≤ (P n).card^2

def skipPairs (P : ℕ → Finset ℂ) (E : ℕ → ℕ → Finset (ℂ × ℂ)) : Keep :=
  fun L n w => w ∉ excluded (P n) L (E L n)

variable {P : ℕ → Finset ℂ} {E : ℕ → ℕ → Finset (ℂ × ℂ)}
  {x : State B} {S : ℕ → Sheet B} {w : ℕ → Tail.Window} {a i k : ℤ}

theorem Boards.area (h : Boards P B) :
    ∃ C : ℕ, 0 < C ∧ ∀ n, (P n).card^2 ≤ C * (box (P n)).card := by
  obtain ⟨C,hC⟩ := exists_nat_gt |B|
  refine ⟨C,by exact_mod_cast (abs_nonneg _).trans_lt hC,fun n => ?_⟩
  have he : (P n).card ≤ C*count (P n) := by
    exact_mod_cast ((h.rate n).trans (mul_le_mul_of_nonneg_right hC.le (Nat.cast_nonneg _)))
  rw [box_card,← mul_assoc,sq]
  exact Nat.mul_le_mul_right _ he

theorem Rare.large (hE : Rare P E) (h : Boards P B) : Large P (skipPairs P E) := by
  obtain ⟨C,hC,hB⟩ := h.area
  intro L q
  filter_upwards [hE L (C*q*(offsets L).card)] with n hn
  have hs : {w ∈ box (P n) | ¬skipPairs P E L n w} ⊆ excluded (P n) L (E L n) := by
    intro w hw
    exact not_not.mp (mem_filter.mp hw).2
  have ht := (card_le_card hs).trans card_image_le
  rw [card_product] at ht
  apply Nat.le_of_mul_le_mul_left _ hC
  rw [← mul_assoc]
  apply (Nat.mul_le_mul_left _ ht).trans
  rw [mul_comm (E L n).card,← mul_assoc]
  exact hn.trans (hB n)

theorem Reads.skipPairs {A : ℕ → Finset (ℂ × ℂ)} (h : Reads x S w)
    (hE : ∀ n, w n ∉ excluded (S n).points n (A n)) (hs : (system B).Swap x a i k) :
    ∀ᶠ n in atTop, (bead S w n i,bead S w n k) ∉ A n := by
  filter_upwards [h.cut_eq hs,h.valid a,h.flags (0,i),eventually_ge_atTop a.natAbs,
    eventually_ge_atTop i.natAbs] with n ht hv hi ha hk hm
  have ho : (a,i) ∈ offsets n := mem_product.mpr
    ⟨mem_Icc.mpr (by omega),mem_Icc.mpr (by omega)⟩
  apply hE n
  refine mem_image.mpr ⟨((bead S w n i,bead S w n k),(a,i)),mem_product.mpr ⟨hm,ho⟩,?_⟩
  have he : (cut S w n i k:ℤ) - Projection.Raw.first (S n).points - a = (w n).1 := by
    rw [ht,col,column_eq hv]
    have := hv.1
    omega
  simp only [center,cut,bead,Sheet.pointAt] at he ⊢
  rw [he,(point_spec (S n).regular ((S n).member _ _ hi)).2,(S n).rank_tag]
  ext <;> simp

end Drawing

end Directions.BandGap.Lift.Rank.Wild
