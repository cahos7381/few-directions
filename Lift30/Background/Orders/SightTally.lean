module

public import Lift30.Background.Orders.SightSpecial

/-!
# Counting the exceptional triples at one target
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Sight

open scoped Classical Pointwise
open Jet
variable {P A B S T U V W : Finset ℂ} {x y z a b c d e p q u v w : ℂ}
  {h m n k j l r s t L K : ℕ} {F : PlaneMap}

def signal (a b c z : ℂ) : ℕ := if a=b ∨ special a b c z then 1 else 0

def readout (a b c z : ℂ) : ℕ := if ordinary a b c z then 1 else 0

theorem accounting (a b c z : ℂ) : 1 ≤ readout a b c z + signal a b c z +
    signal a c b z + signal b c a z := by
  by_cases h : ordinary a b c z
  · rw [readout,ite_eq_left h]
    omega
  by_contra! hh
  have h₁ : ¬ (a=b ∨ special a b c z) := fun e => by
    rw [signal,ite_eq_left e] at hh; omega
  have h₂ : ¬ (a=c ∨ special a c b z) := fun e => by
    simp only [signal,ite_eq_left e] at hh; omega
  have h₃ : ¬ (b=c ∨ special b c a z) := fun e => by
    simp only [signal,ite_eq_left e] at hh; omega
  apply h
  unfold ordinary
  tauto

theorem pair_charge (hg : General P) (hh : 0<h) (hz : z∈P) (ht : thin P h k)
    (ha : a∈neighbors P h z) (hb : b∈neighbors P h z) :
    (∑ c∈neighbors P h z, signal a b c z) ≤
      (1+k) + if a=b then (neighbors P h z).card else 0 := by
  unfold signal
  by_cases he : a=b
  · simp [he]
  simp only [he,false_or,ite_false,add_zero,sum_boole,Nat.cast_id]
  exact special_size hg hh hz ha hb he ht

theorem double_charge (hg : General P) (hh : 0<h) (hz : z∈P) (ht : thin P h k)
    (ha : a∈neighbors P h z) :
    (∑ b∈neighbors P h z, ∑ c∈neighbors P h z, signal a b c z) ≤
      (neighbors P h z).card * (k+2) := by
  refine (sum_le_sum fun b hb => pair_charge hg hh hz ht ha hb).trans ?_
  rw [sum_add_distrib,sum_const,smul_eq_mul,sum_ite_eq,ite_eq_left ha]
  exact le_of_eq (by ring)

theorem three_charge (hg : General P) (hh : 0<h) (hz : z∈P) (ht : thin P h k) :
    let S := neighbors P h z
    (∑ a∈S, ∑ b∈S, ∑ c∈S, signal a b c z) ≤ S.card^2 * (k+2) := by
  dsimp only
  refine (sum_le_sum fun a ha => double_charge hg hh hz ht ha).trans ?_
  rw [sum_const,smul_eq_mul,sq,mul_assoc]

end Sight

end Directions
