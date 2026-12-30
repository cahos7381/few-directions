module

public import Lift30.Background.Groups.SpanPad

/-!
# A nine-connector family and its exact upper endpoint
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Join

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical Turn.Run Turn.Rim Turn.Neck Turn.Full
variable {P Q S V R : Finset ℂ} {F L : PlaneMap} {A B C D : Finset ℕ}
  {g α β x y : ℂ} {a b c d e f i j k l h n m N r t p q u v w : ℕ}
variable {s z M L₀ : ℕ}

def score (a b : ℕ) := 24*b*a+18*a^2+36*a

theorem expand (ha : 3≤a) (b : ℕ) :
    lengthD a b+4=b*a+3*a ∧ E a+2*a=a^2+1 := by
  constructor
  · unfold lengthD
    rw [add_mul]
    omega
  unfold E
  have he : a-1+1=a := by omega
  nlinarith [congrArg (fun x => x^2) he]

theorem nine_length (ha : 3≤a) (b : ℕ) :
    2*(3*lengthD a b+9*(lengthD a b+E a+1))+60=score a b := by
  obtain ⟨h,h'⟩ := expand ha b
  unfold score
  rw [show 24*b*a=24*(b*a) by ring]
  omega

theorem nine_min (ha : 3≤a) (hn : 13*a+2*b≤n) :
    4*(4*lengthD a b+2*E a+6)+40≤(n+2)^2 := by
  obtain ⟨h,h'⟩ := expand ha b
  nlinarith [Nat.mul_self_le_mul_self (show 13*a+2*b+2≤n+2 by omega),
    Nat.zero_le (b*a),Nat.zero_le (b^2)]

theorem nine (ha : 3≤a) (hn : 13*a+2*b≤n) (hm : Full.band n<m) (hv : m≤2*w+2)
    (hu : 2*w+62≤score a b) : ∃ C, EndBlock C a w ∧ C.card≤13*a+2*b := by
  have ht := nine_length ha b
  have hl := nine_min ha hn
  unfold Full.band at hm
  exact bridge_frame (l:=9) ha b (by omega) (by omega)

end Turn.Join

end Directions
