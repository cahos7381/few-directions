/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Local.LCFinite

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace LocalSize

/-! Digit translations at the contracting scale. -/

variable {A : Finset ℂ} {q : ℂ} {r e H n : ℕ}

theorem nat_step (hs : Step A r 1) (i : ℕ) : Step A (i*r) i := by
  induction i with
  | zero => simpa using Step.zero A
  | succ i ih => rw [Nat.succ_mul,Nat.cast_succ];exact ih.add hs

theorem digit_steps (hd : Action A e q) (hs : Step A r 1) (H n : ℕ) :
    Moves A (n*(H*r+2*e)) (digits H q n) := by
  induction n with
  | zero =>
    intro t ht
    rw [digits,mem_singleton] at ht
    rw [ht,Nat.zero_mul]
    exact Step.zero _
  | succ n ih =>
    intro t ht
    obtain ⟨i,hi,x,hx,rfl⟩ := digit_mem.mp ht
    have h' := ((nat_step hs i).mono (Nat.mul_le_mul_right r hi.le)).add (hd.scale (ih x hx))
    exact h'.mono (by apply le_of_eq;ring)

theorem offset_moves (hd : Action A e q) (hs : Step A r 1) (H n : ℕ) :
    Moves A (n*(H*r+4*e)) (offsets q H n) := by
  intro t ht
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
  rw [div_eq_inv_mul]
  have hh := (inv_action (power_action hd n)).scale (digit_steps hd hs H n x hx)
  exact hh.mono (by apply le_of_eq; ring)

theorem offset_count (hq : q≠0) (H n : ℕ) :
    (offsets q H n).card = (digits H q n).card :=
  card_image_of_injective _ fun _ _ h => (div_left_inj₀ (pow_ne_zero n hq)).mp h

theorem offset_nonempty (q : ℂ) (hH : 2≤H) (n : ℕ) : (offsets q H n).Nonempty :=
  (show (digits H q n).Nonempty from ⟨_,digit_zero hH q n⟩).image _

end LocalSize

end ComplexGap

end Directions.Critical
