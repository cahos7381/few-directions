/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Geometry.CriticalConverse

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! An angular chart with the horizontal direction present and a possibly empty horizontal axis. -/

open Complex
variable {P Q : Finset ℂ} {o p q u v w z : ℂ} {F : PlaneMap}
  {A B D E : Finset ℝ} {x y t s a b c d e : ℝ} {i j k m n r : ℕ}

def upper (P : Finset ℂ) (t : ℝ) := radii P (spoke t)

def lower (P : Finset ℂ) (t : ℝ) := radii P (-spoke t)

structure Adjacent (P : Finset ℂ) (x y : ℝ) : Prop where
  left : x ∈ spokes P
  right : y ∈ spokes P
  lt : x < y
  next : ∀ t ∈ spokes P, x < t → y ≤ t

def SingleRay (P : Finset ℂ) (x : ℝ) := upper P x = {1}

def UnitPair (P : Finset ℂ) (x : ℝ) := SingleRay P x ∧ lower P x = {1}

structure Front (P : Finset ℂ) : Prop where
  crit : Critical P
  bal : Balanced P 0
  horizontal : code 1 ∈ codes P
  many : 1 < (spokes P).card

theorem upper_pos (hx : x ∈ upper P t) : 0 < x := radii_pos (spoke_ne _) hx

theorem lower_pos (hx : x ∈ lower P t) : 0 < x := radii_pos (neg_ne_zero.mpr (spoke_ne _)) hx

theorem upper_mem (hx : x ∈ upper P t) : x • spoke t ∈ P := radii_mem (spoke_ne _) hx

theorem lower_mem (hx : x ∈ lower P t) : x • -spoke t ∈ P :=
  radii_mem (neg_ne_zero.mpr (spoke_ne _)) hx

theorem SingleRay.point (h : SingleRay P t) : spoke t ∈ P := by
  simpa using upper_mem (show (1:ℝ) ∈ upper P t from h.symm ▸ mem_singleton_self _)

theorem SingleRay.spoke_mem (h : SingleRay P t) : t ∈ spokes P := by
  simpa [spoke,angle] using mem_spokes h.point (by simp [spoke])

theorem SingleRay.one (h : SingleRay P t) : (1:ℝ) ∈ upper P t := h.symm ▸ mem_singleton_self _

theorem SingleRay.card (h : SingleRay P t) : (upper P t).card = 1 := by rw [h,card_singleton]

theorem UnitPair.minus (h : UnitPair P t) : (1:ℝ) ∈ lower P t := h.2.symm ▸ mem_singleton_self _

theorem Adjacent.ranks (h : Adjacent P x y) :
    idx (spokes P) y = idx (spokes P) x + 1 := by
  have hh : gap (spokes P) x y = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro t ht
    obtain ⟨ht,hl,hu⟩ := mem_filter.mp ht
    exact hu.not_ge (h.next t ht hl)
  have he := gap_card h.left h.lt
  rw [hh,card_empty,add_zero] at he
  exact he.symm

theorem adjacent_values (hi : i+1 < (spokes P).card) :
    Adjacent P (value (spokes P) i) (value (spokes P) (i+1)) := by
  have h : i < (spokes P).card := by omega
  refine ⟨value_mem h,value_mem hi,value_lt (by omega) hi,?_⟩
  intro t ht hl
  by_contra! hu
  have h₁ := idx_incr (value_mem h) hl
  have h₂ := idx_incr ht hu
  rw [value_idx h] at h₁
  rw [value_idx hi] at h₂
  omega

theorem mix_chord (hu : a ∈ upper P x) (hv : b ∈ lower P y) :
    mix x a y b ∈ angles P :=
  chord_pair (upper_mem hu) (lower_mem hv) (upper_pos hu) (lower_pos hv)

theorem mix_chord' (hv : a ∈ lower P x) (hu : b ∈ upper P y) :
    mix x a y b ∈ angles P := by
  rw [mix_swap]
  exact mix_chord hu hv

namespace Front

variable (h : Front P)
include h

theorem balance (x : ℝ) : (lower P x).card = (upper P x).card := radii_balance h.bal (spoke_ne x)

theorem up (hx : x ∈ spokes P) : (upper P x).Nonempty := upper_exists h.bal hx

theorem down (hx : x ∈ spokes P) : (lower P x).Nonempty :=
  card_pos.mp (by rw [h.balance];exact card_pos.mpr (h.up hx))

theorem along (hx : x ∈ spokes P) : x ∈ angles P := spokes_subset h.bal.mem hx

theorem inside (hx : x ∈ spokes P) (hy : y ∈ spokes P) (hl : x < y) :
    (upper P x).card + (upper P y).card ≤ (gap (angles P) x y).card + 1 := by
  have ht : Ratios (lower P y) (upper P x) (segment (angles P) x y) :=
    ⟨h.down hy,h.up hx,fun _ ht => lower_pos ht,fun _ ht => upper_pos ht,
      fun _ ht _ hu => mix_ratio hl (mix_chord hu ht) (upper_pos hu) (lower_pos ht)⟩
  rw [add_comm,←h.balance y]
  apply ht.card.trans
  exact Nat.add_le_add_right card_image_le _

end Front

end Directions.Critical
