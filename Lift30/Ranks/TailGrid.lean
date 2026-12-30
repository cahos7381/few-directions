/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.LiftSparse

/-!
# A double count in a sliding window of adjacent exchanges
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Tail

variable {ι : Type*} {m k r : ℕ}

structure Grid (ι : Type*) where
  rank : ℤ → ι → ℤ
  hit : ι → ι → ℤ
  injective : ∀ j, Function.Injective (rank j)
  matching : ∀ {x y z}, x ≠ y → x ≠ z → hit x y = hit x z → y = z
  adjacent : ∀ {x y}, x ≠ y → |rank (hit x y) x - rank (hit x y) y| ≤ 1

abbrev Window := ℤ × ℤ

def axis (r : ℕ) : Finset ℤ := Icc (-(r:ℤ)) r

@[simp] theorem size_axis (r : ℕ) : (axis r).card = 2*r+1 := by
  rw [axis, Int.card_Icc]
  omega

def box (r : ℕ) := axis r ×ˢ axis r

@[simp] theorem size_box (r : ℕ) : (box r).card = (2*r+1)^2 := by
  rw [box, card_product, size_axis, sq]

variable (g : Grid ι)

def inside (k : ℕ) (w : Window) (x : ι) : Prop :=
  g.rank w.1 x ∈ Icc w.2 (w.2+k)

def uses (k : ℕ) (a : ι × ι) (w : Window) : Prop :=
  g.hit a.1 a.2 = w.1 ∧ inside g k w a.1 ∧ inside g k w a.2

def localPair (r : ℕ) (a : ι × ι) : Prop :=
  a.1 ≠ a.2 ∧ g.hit a.1 a.2 ∈ axis r ∧
  g.rank (g.hit a.1 a.2) a.1 ∈ axis r ∧ g.rank (g.hit a.1 a.2) a.2 ∈ axis r

theorem covers (a : ι × ι) (h : localPair g r a) (hk : r+k ≤ m) :
    k ≤ ((box m).filter (uses g k a)).card := by
  let j := g.hit a.1 a.2
  let x := g.rank j a.1
  let y := g.rank j a.2
  have hj : -(r:ℤ) ≤ j ∧ j ≤ r := mem_Icc.mp h.2.1
  have hx : -(r:ℤ) ≤ x ∧ x ≤ r := mem_Icc.mp h.2.2.1
  have hy : -(r:ℤ) ≤ y ∧ y ≤ r := mem_Icc.mp h.2.2.2
  have ha : |x-y| ≤ 1 := g.adjacent h.1
  rw [abs_le] at ha
  let I := Icc (max x y - (k:ℤ)) (min x y)
  have hi : k ≤ I.card := by rw [Int.card_Icc]; omega
  apply hi.trans
  apply card_le_card_of_injOn (fun s => (j,s))
  · intro s hs
    obtain ⟨hs,hs'⟩ := mem_Icc.mp (show s ∈ I from hs)
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ?_,mem_Icc.mpr ?_⟩,
      rfl,mem_Icc.mpr ?_,mem_Icc.mpr ?_⟩
    · change -(m:ℤ) ≤ j ∧ j ≤ m
      omega
    · change -(m:ℤ) ≤ s ∧ s ≤ m
      omega
    · change s ≤ x ∧ x ≤ s+k
      omega
    · change s ≤ y ∧ y ≤ s+k
      omega
  intro i _ j _ h'
  exact congrArg Prod.snd h'

theorem boole_nat {γ : Type*} (A : Finset γ) (p : γ → Prop) :
    (A.filter p).card = ∑ a ∈ A, if p a then (1:ℕ) else 0 := by
  rw [sum_boole, Nat.cast_id]

theorem aggregate {α β : Type*} (S : Finset α) (T : Finset β) (E : α → β → Prop)
    (h : ∀ a ∈ S, k ≤ (T.filter (E a)).card) :
    k*S.card ≤ ∑ t ∈ T, (S.filter (fun a => E a t)).card := by
  have he : ∑ t ∈ T, (S.filter (fun a => E a t)).card =
      ∑ a ∈ S, (T.filter (E a)).card := by
    simp only [boole_nat]
    rw [sum_comm]
  rw [he, mul_comm, ← Nat.cast_id S.card, ← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum h

theorem count_incident (S : Finset (ι × ι))
    (h : ∀ a ∈ S, localPair g r a) (hk : r+k ≤ m) :
    k*S.card ≤ ∑ w ∈ box m, (S.filter (fun a => uses g k a w)).card :=
  aggregate _ _ (uses g k) fun a ha => covers g a (h _ ha) hk

end Directions.BandGap.Lift.Tail
