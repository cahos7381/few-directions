/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.RichBlock

/-!
# Large families of surviving quadruples without a matching assumption
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Rich

open _root_.Directions.BandGap.Lift.Incidence Filter Function
open Directions.LatticeGap

variable {P : Finset ℂ} {Q F : ℤ → ℂ} {g : ℤ → ℤ → ℤ}
  {S X U Y Z E : Finset ℤ} {K n L m N H C B J A : ℕ} {x a b d e i j : ℤ}
  {v u z τ c : ℤ → ℝ} {δ : ℝ}

structure Ample (S : Finset ℤ) (Q : ℤ → ℂ) (K m : ℕ) (X : Finset ℤ) : Prop where
  inside : X ⊆ S
  safe : ∀ x ∈ X, x ∉ rare S Q K m
  size : 11*m ≤ X.card

theorem ample_of_cluster (hx : Cluster n (2*m) X)
    (hr : (rare (Tail.axis n) Q K m).card < m) :
    Ample (Tail.axis n) Q K m (X \ rare (Tail.axis n) Q K m) := by
  refine ⟨fun _ hh => hx.inside (mem_sdiff.mp hh).1,fun _ hh => (mem_sdiff.mp hh).2,?_⟩
  have ht : X.card ≤ (X \ rare (Tail.axis n) Q K m).card
      + (rare (Tail.axis n) Q K m).card := card_le_card_sdiff_add_card
  have hs := hx.size
  omega

def survivors (g : ℤ → ℤ → ℤ) (S : Finset ℤ) (Q : ℤ → ℂ) (K B : ℕ)
    (E X U Y Z : Finset ℤ) : Finset Four :=
  let L := block g S Q K
  chain X fun x =>
  chain (U \ L E x) fun u =>
  chain (Y \ (L (E ∪ band B (g x u)) x ∪ L E u)) fun y =>
    Z \ (L (E ∪ band B (g x u) ∪ band B (g x y)) x ∪ L E u ∪ L E y)

theorem survive_many (hi : Set.InjOn Q ↑S) (hr : Reads S Q F g)
    (he : K*E.card ≤ m) (hb : K*(2*B+1) ≤ m)
    (hx : Ample S Q K m X) (hu : Ample S Q K m U)
    (hy : Ample S Q K m Y) (hz : Ample S Q K m Z) :
    m^4 ≤ (survivors g S Q K B E X U Y Z).card := by
  have h₀ {A : Finset ℤ} (ha : Ample S Q K m A) {R : Finset ℤ} (hR : R.card ≤ 10*m) :
      m ≤ (A \ R).card := by
    have ht : A.card ≤ (A \ R).card + R.card := card_le_card_sdiff_add_card
    have hs := ha.size
    omega
  have h₁ {A : Finset ℤ} (ha : Ample S Q K m A) {x : ℤ} (h : x ∈ A) :
      (block g S Q K E x).card ≤ 2*m := by
    have hl := block_bound hi hr (ha.inside h) (ha.safe _ h) E
    omega
  have h₂ (t : ℤ) : K*(E ∪ band B t).card ≤ 2*m := by
    have ht := Nat.mul_le_mul_left K (card_union_le E (band B t))
    have hs := (Nat.mul_le_mul_left K (band_small B t)).trans hb
    rw [mul_add] at ht
    omega
  have h₃ (s t : ℤ) : K*(E ∪ band B s ∪ band B t).card ≤ 3*m := by
    have ht := Nat.mul_le_mul_left K (card_union_le (E ∪ band B s) (band B t))
    have hs := (Nat.mul_le_mul_left K (band_small B t)).trans hb
    rw [mul_add] at ht
    have := h₂ s
    omega
  rw [show m^4 = m*(m*(m*m)) by ring]
  refine chain_lower ((by omega : m ≤ 11*m).trans hx.size) fun x h =>
    chain_lower (h₀ hu ((h₁ hx h).trans (by omega))) fun u h' => ?_
  have h' := (mem_sdiff.mp h').1
  have h₄ := block_bound hi hr (hx.inside h) (hx.safe _ h)
  refine chain_lower (h₀ hy ((card_union_le ..).trans ((Nat.add_le_add
    (h₄ (E ∪ band B (g x u))) (h₁ hu h')).trans ?_))) ?_
  · have := h₂ (g x u)
    omega
  intro y h''
  have h'' := (mem_sdiff.mp h'').1
  apply h₀ hz
  apply (card_union_le ..).trans
  apply (Nat.add_le_add ((card_union_le ..).trans (Nat.add_le_add
    (h₄ (E ∪ band B (g x u) ∪ band B (g x y))) (h₁ hu h'))) (h₁ hy h'')).trans
  have := h₃ (g x u) (g x y)
  omega

end Directions.BandGap.Lift.Rich
