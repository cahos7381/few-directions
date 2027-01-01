/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Local.LCBox

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace LocalSize

/-! Translation estimates for a product of digit sets. -/

open IntermediateField
variable {d H n D P : ℕ} {q : ℂ} {v : Fin d → ℂ}

variable {A : Finset ℂ} {e r : ℕ}

theorem shifts_nat {t : ℂ} (hs : Step A r t) (i : ℕ) :
    Step A (i*r) (i*t) := by
  induction i with
  | zero => simpa using Step.zero A
  | succ i ih =>
    rw [Nat.succ_mul,Nat.cast_succ,add_mul,one_mul]
    exact ih.add hs

theorem shifts_digit (hd : Action A e q) {t : ℂ} (hs : Step A r t) (H n : ℕ) :
    ∀ y∈digits H q n, Step A (n*(H*r+2*e)) (y*t) := by
  induction n with
  | zero =>
    intro y hy
    rw [digits,mem_singleton] at hy
    rw [hy,Nat.zero_mul,zero_mul]
    exact Step.zero _
  | succ n ih =>
    intro y hy
    obtain ⟨i,hi,x,hx,rfl⟩ := digit_mem.mp hy
    rw [add_mul (i:ℂ),mul_assoc q]
    exact (((shifts_nat hs i).mono (Nat.mul_le_mul_right r hi.le)).add
      (hd.scale (ih x hx))).mono (by apply le_of_eq;ring)

theorem shifts_offset (hd : Action A e q) {t : ℂ} (hs : Step A r t) (H n : ℕ) :
    ∀ y∈offsets q H n, Step A (n*(H*r+4*e)) (y*t) := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  rw [div_eq_inv_mul,mul_assoc]
  exact ((inv_action (power_action hd n)).scale (shifts_digit hd hs H n x hx)).mono
    (by apply le_of_eq;ring)

theorem shifts_sum {f : Fin d → ℂ} (S : Finset (Fin d))
    (hs : ∀ i∈S, Step A r (f i)) : Step A (S.card*r) (∑ i∈S, f i) := by
  induction S using Finset.induction_on with
  | empty => simpa using Step.zero A
  | @insert i S hi ih =>
    rw [card_insert_of_notMem hi,add_mul,one_mul,sum_insert hi,add_comm (f i)]
    exact (ih (fun j hj => hs j (mem_insert_of_mem hj))).add (hs i (mem_insert_self ..))

theorem shifts_box (hd : Action A e q) (hs : ∀ i, Step A r (v i)) (H n : ℕ) :
    Moves A (d*(n*(H*r+4*e))) (boxPoints v (offsets q H n)) := by
  intro t ht
  obtain ⟨b,hb,rfl⟩ := mem_image.mp ht
  have h := shifts_sum (f:=fun i => b i * v i) univ
    (fun i _ => shifts_offset hd (hs i) H n _ (Fintype.mem_piFinset.mp hb i))
  rw [card_univ,Fintype.card_fin] at h
  exact h

end LocalSize

end ComplexGap

end Directions.Critical
