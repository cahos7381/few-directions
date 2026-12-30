/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.WindowSnug

/-!
# Logarithmically many distance scales per anchor
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Angles

open Wiring Rank.Projection
variable {P A X U Y : Finset ℂ} {K n M C B D H L R S T q k m t i j a b : ℕ}
  {x y z u p w : ℂ} {e : ℂ × ℂ}

def inner (P : Finset ℂ) (x u : ℂ) :=
  P.filter fun z => ‖z-x‖ ≤ ‖u-x‖/4

def outer (P : Finset ℂ) (x u : ℂ) :=
  P.filter fun z => ‖z-x‖ ≤ 4*‖u-x‖

def Doubles (P : Finset ℂ) (x u : ℂ) : Prop :=
  2*(inner P x u).card ≤ (outer P x u).card

theorem inner_left (P : Finset ℂ) (x u : ℂ) : inner P x u ⊆ outer P x u := by
  intro z hz
  obtain ⟨hz,hn⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨hz,by linarith [norm_nonneg (u-x)]⟩

theorem inner_right (P : Finset ℂ) (x u : ℂ) : inner P u x ⊆ outer P x u := by
  intro z hz
  obtain ⟨hz,hn⟩ := mem_filter.mp hz
  rw [norm_sub_rev x u] at hn
  refine mem_filter.mpr ⟨hz,?_⟩
  have h := norm_sub_le_norm_sub_add_norm_sub z u x
  linarith [norm_nonneg (u-x)]

theorem pair_scale (P : Finset ℂ) (hne : x ≠ u) : Doubles P x u ∨ Doubles P u x := by
  have hd : Disjoint (inner P x u) (inner P u x) := by
    apply disjoint_left.mpr
    intro z hz hz'
    have h₁ := (mem_filter.mp hz).2
    have h₂ := (mem_filter.mp hz').2
    rw [norm_sub_rev x u] at h₂
    rw [norm_sub_rev z u] at h₂
    linarith only [h₁,h₂,norm_sub_le_norm_sub_add_norm_sub u z x,
      norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)]
  rcases le_total (inner P x u).card (inner P u x).card with h|h
  · left
    have he := card_le_card (union_subset (inner_left P x u) (inner_right P x u))
    rw [card_union_of_disjoint hd] at he
    unfold Doubles
    omega
  right
  have he := card_le_card (union_subset (inner_left P u x) (inner_right P u x))
  rw [card_union_of_disjoint hd.symm] at he
  unfold Doubles
  omega

def scale (P : Finset ℂ) (x u : ℂ) : ℕ := Nat.log 2 (inner P x u).card

def depth (n : ℕ) : ℕ := Nat.log 2 n + 1

theorem scale_small (P : Finset ℂ) (x u : ℂ) : scale P x u < depth P.card :=
  Nat.lt_succ_of_le (Nat.log_mono_right (card_le_card (filter_subset ..)))

theorem same_scale (hx : x ∈ P) (hw : Doubles P x w) (h : scale P x u = scale P x w) :
    ‖u-x‖ ≤ 16*‖w-x‖ := by
  by_contra! hn
  have hs : outer P x w ⊆ inner P x u := by
    intro z hz
    obtain ⟨hz,he⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hz,by linarith⟩
  have hp : (inner P x w).card ≠ 0 :=
    (card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,by rw [sub_self,norm_zero]; positivity⟩⟩).ne'
  have hl := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (inner P x u).card
  unfold scale at h
  rw [h,pow_succ,mul_comm] at hl
  exact hl.not_ge ((Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 hp)).trans
    (hw.trans (card_le_card hs)))

end Directions.BandGap.Lift.Angles
