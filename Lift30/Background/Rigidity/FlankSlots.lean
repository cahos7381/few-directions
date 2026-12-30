module

public import Lift30.Background.Rigidity.FlankPeak

/-!
# Counting the integral points 2i + j ≤ s
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Flank

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical Turn.Run Turn.Rim Turn.Neck
variable {P Q S V R : Finset ℂ} {F L : PlaneMap} {A B C D : Finset ℕ}
  {g α β x y : ℂ} {a b c d e i j k l h n m N r t p q u v w : ℕ}
variable {M : ℕ}
abbrev Slot := Sigma (fun _ : ℕ => ℕ)

def slots (s : ℕ) : Finset Slot :=
  (range (s/2+1)).sigma (fun i => range (s-2*i+1))

def amount (s : ℕ) := (s/2+1)*(s+1-s/2)

theorem slot_mem {s : ℕ} : (⟨i,j⟩ : Slot)∈slots s ↔ 2*i+j≤s := by
  simp only [slots,mem_sigma,mem_range]
  omega

theorem slots_card (s : ℕ) : (slots s).card=amount s := by
  let a := s/2+1
  have he : (∑ i∈range a, (s-2*i+1))+(∑ i∈range a, i)*2=a*(s+1) := by
    rw [sum_mul,←sum_add_distrib]
    refine (sum_const_nat (m:=s+1) ?_).trans (by rw [card_range])
    intro i hi
    rw [mem_range] at hi
    unfold a at hi
    omega
  rw [sum_range_id_mul_two] at he
  have ha : a*(a-1)=a*(s/2) := by rw [show a-1=s/2 by unfold a;omega]
  rw [ha] at he
  simp only [slots,card_sigma,card_range,amount,Nat.mul_sub]
  exact Nat.eq_sub_of_add_eq he

theorem amount_floor (s : ℕ) : amount s=(s+2)^2/4 := by
  rw [amount]
  rcases Nat.even_or_odd s with ⟨k,rfl⟩|⟨k,rfl⟩
  · rw [show (k+k)/2=k by omega,show k+k+1-k=k+1 by omega]
    rw [show (k+k+2)^2=(k+1)*(k+1)*4 by ring,Nat.mul_div_cancel]
    decide
  rw [show (2*k+1)/2=k by omega,show 2*k+1+1-k=k+2 by omega]
  rw [show (2*k+1+2)^2=(k+1)*(k+2)*4+1 by ring]
  omega

end Turn.Flank

end Directions
