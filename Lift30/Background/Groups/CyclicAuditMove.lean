module

public import Lift30.Background.Groups.CyclicAuditRanks

/-!
# Sum of exponents under rotation and a balanced representative
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Mask

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical Turn.Run Turn.Rim Turn.Neck
variable {P Q S V R : Finset ℂ} {F L : PlaneMap} {A B C D : Finset ℕ}
  {g α β x y : ℂ} {a b c d e f i j k l h n m N r t p q u v w : ℕ}
variable {M s z offset fuel mask rem : ℕ}

def back (N j i : ℕ) := if i<j then i+N-j else i-j

theorem back_lt (hi : i<N) (hj : j<N) : back N j i<N := by
  unfold back
  split <;> omega

theorem back_inj (hA : A⊆range N) (hj : j<N) : Set.InjOn (back N j) ↑A := by
  intro x hx y hy he
  have := mem_range.mp (hA hx)
  have := mem_range.mp (hA hy)
  unfold back at he
  split_ifs at he <;> omega

theorem moment (hA : A⊆range N) (hj : j<N) :
    (∑ i∈A.image (back N j), i)+A.card*j=(∑ i∈A, i)+N*rank A j := by
  rw [sum_image (back_inj hA hj),rank,card_filter,mul_sum]
  have ht : ∑ _∈A, j=A.card*j := by simp
  rw [←ht,←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  unfold back
  split <;> simp <;> omega

theorem moment_min (hA : A⊆range N)
    (hm : ∀ j∈A, (∑ i∈A, i)≤(∑ i∈A.image (back N j), i)) :
    Balanced N A := by
  intro j hj
  have := moment hA (mem_range.mp (hA hj))
  have := hm j hj
  omega

end Turn.Mask

end Directions
