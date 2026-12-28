module

public import Directions.Occupancy.GraphFamily

/-!
# A common numerical bound for the first grid

With a on-curve points and b exceptions, we will produce at least ab/2
different graphs. If the whole point set has size at most C a and at most
twice as many directions as points, the grid forces b to be bounded in
terms of C alone.
-/

@[expose] public section

noncomputable section
open Finset
open scoped Pointwise

namespace Directions

namespace Grid

theorem at_most_two {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    {S : Finset α} {f : α → ι} (other : α → α)
    (hf : ∀ x ∈ S, ∀ y ∈ S, f x = f y → y = x ∨ y = other x) :
    S.card ≤ 2 * (S.image f).card := by
  apply card_le_mul_card_image S 2
  intro b hb
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hb
  apply le_trans _ (card_le_two (a := x) (b := other x))
  apply card_le_card
  intro y hy
  obtain ⟨hy', he⟩ := mem_filter.mp hy
  rw [mem_insert, mem_singleton]
  exact hf x hx y hy' he.symm

def exceptionBound (C : ℕ) := constant (70 * C) / 16

theorem exceptions {ι : Type*} {I : Finset ι} {R : ι → Pt → Prop}
    {a b n m C : ℕ} {X Y : Finset ℝ}
    (hc : 0 < C) (ha : 512 ≤ a) (hn : n ≤ C * a) (hm : m ≤ 2 * n)
    (hx : X.card ≤ m) (hy : Y.card ≤ m)
    (hi : a * b ≤ 2 * I.card)
    (hh : ∀ i ∈ I, Hits (R i) X Y (a - 3))
    (ho : ∀ i ∈ I, Orderable (R i)) (hd : DeterminedByThree R I) :
    b ≤ exceptionBound C := by
  let s := (a - 3) / 32
  have hs : 8 ≤ s := by unfold s; omega
  have hle : m ≤ 70 * C * s := by
    calc
      _ ≤ 2 * (C * a) := hm.trans (Nat.mul_le_mul_left _ hn)
      _ ≤ 2 * (C * (35 * s)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by unfold s; omega))
      _ = _ := by ring
  have hh' : ∀ i ∈ I, Hits (R i) X Y (32 * s) := by
    intro i h
    obtain ⟨S, hS, hsize, hr⟩ := hh _ h
    exact ⟨S, hS, by unfold s; omega, hr⟩
  have hbound := family_bound (show 0 < 70 * C by positivity) hs
    (hx.trans hle) (hy.trans hle) hh' ho hd
  have hs' : 32 * s ≤ a := by unfold s; omega
  unfold exceptionBound
  rw [Nat.le_div_iff_mul_le (by decide : 0 < 16)]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*s by omega)
  calc
    2*s*(b*16) = 32*s*b := by ring
    _ ≤ a*b := Nat.mul_le_mul_right _ hs'
    _ ≤ 2*I.card := hi
    _ ≤ 2*(constant (70*C)*s) := Nat.mul_le_mul_left _ hbound
    _ = _ := by ring

end Grid
end Directions
