/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.WildRare
public import Frontier.Flows.WildWitness

/-!
# Avoiding all polynomially distant angular witnesses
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
variable {P : ℕ → Finset ℂ} {D : ℕ}

def Subpower (b n : ℕ → ℕ) : Prop :=
  ∀ k : ℕ, ∀ᶠ j in atTop, b j ^ k < n j

structure SlowLines (P : ℕ → Finset ℂ) (D : ℕ) : Prop where
  bound : ∃ b : ℕ → ℕ, (∀ n, LineBound (P n) (b n)) ∧
    Subpower (fun n => b n + 1) (fun n => (P n).card)
  count : ∀ n, (lines (P n)).card ≤ D * (P n).card

theorem exists_root (L N : ℕ) : ∃ R : ℕ, N ≤ R^(L+1) :=
  ⟨N,Nat.le_self_pow (Nat.succ_ne_zero L) N⟩

def rootBound (L N : ℕ) := Nat.find (exists_root L N)

def alarms (P : Finset ℂ) (L : ℕ) :=
  Angles.witnesses P L (rootBound L P.card)

theorem small_root {d L N : ℕ} (hd : d < rootBound L N) : d^(L+1) < N :=
  lt_of_not_ge (Nat.find_min (exists_root L N) hd)

theorem SlowLines.rare (hl : SlowLines P D) (h : Boards P B) :
    Rare P (fun L n => alarms (P n) L) := by
  intro L q
  obtain ⟨b,hb,hb'⟩ := hl.bound
  obtain ⟨H,hH⟩ := Angles.power q D L (L+1) (Nat.succ_pos _)
  filter_upwards [hb' H] with n hn
  exact (hH (h.regular n) (hb n) (hl.count n) (Nat.find_spec (exists_root L (P n).card)) hn).le

theorem subpower_shift {y b f : ℕ → ℕ} (hy : Tendsto y atTop atTop)
    (hb : Subpower b y) (C : ℕ) (hf : ∀ᶠ n in atTop, f n ≤ b n+C) : Subpower f y := by
  intro k
  filter_upwards [hy.eventually (eventually_gt_atTop ((C+2)^(2*k))),hb (2*k),hf]
    with n hn hh he
  by_cases h : b n ≤ C+2
  · have hi : f n ≤ (C+2)^2 := by nlinarith
    apply lt_of_le_of_lt (Nat.pow_le_pow_left hi k)
    rwa [← pow_mul]
  have hi : f n ≤ b n^2 := by nlinarith
  apply lt_of_le_of_lt (Nat.pow_le_pow_left hi k)
  rwa [← pow_mul]

end Drawing

end Directions.BandGap.Lift.Rank.Wild
