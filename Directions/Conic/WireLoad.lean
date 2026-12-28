module

public import Directions.Conic.WireExchange

/-!
# Total certified pairs and the two types of loss
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Wiring

open scoped Classical
open Grid Corners Views Views.Spread Observers
variable {P A B V X Y : Finset ℂ} {S : Finset ℝ} {x y z t p q a b c d : ℂ}
    {n m k r i j l u v w g b₀ s e N M K : ℕ}

variable {R T L H W D B₁ : ℕ} {I : Finset ℕ} {a₀ a₁ : ℕ × ℂ}
namespace Local

def total (P : Finset ℂ) (I : Finset ℕ) (r b R : ℕ) :=
  ∑ s∈I,∑ p∈P,tally P s r b R p

theorem total_eq (P : Finset ℂ) (I : Finset ℕ) (r b R : ℕ) :
    total P I r b R = ∑ i∈range r,∑ j∈range b,(counted P I R (i+j+97)).card := by
  unfold total
  rw [←sum_product']
  simp only [tally,counted,card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]

theorem total_le (hP : Regular P) (I : Finset ℕ) (r b R : ℕ) :
    2*total P I r b R ≤ r*b*(I.card*P.card+litSquare P R) := by
  rw [total_eq,mul_sum]
  have h (i) (_ : i∈range r) :
      2*(∑ j∈range b,(counted P I R (i+j+97)).card) ≤ b*(I.card*P.card+litSquare P R) := by
    rw [mul_sum]
    simpa only [sum_const,card_range,smul_eq_mul] using
      sum_le_sum (s:=range b) fun j _ => count_two hP I R (i+j+97)
  simpa only [sum_const,smul_eq_mul,card_range,mul_assoc] using sum_le_sum h

def broken (P : Finset ℂ) (I : Finset ℕ) (r b : ℕ) :=
  ∑ s∈I,(damaged P (stretch r b) s).card

def missed (P : Finset ℂ) (I : Finset ℕ) (r b : ℕ) :=
  ∑ s∈I,∑ i∈range r,(lost P (b+193) (s+i)).card

theorem raw (hP : Regular P) (hr : 2*R≤r) (I : Finset ℕ) (b : ℕ) :
    r*b*(I.card*P.card) ≤ r*b*litSquare P R + 2*r*b*broken P I r b +
       4*(I.card*P.card*(r*2890)+b*missed P I r b) := by
  have h := sum_le_sum (s:=I) fun s _ => at_start hP hr s b
  simp only [sum_add_distrib,←mul_sum,sum_const,smul_eq_mul] at h
  have ht := total_le hP I r b R
  unfold total at ht
  unfold broken missed
  linarith only [h,ht]

end Local

end Wiring

end Directions
