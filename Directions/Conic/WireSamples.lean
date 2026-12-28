module

public import Directions.Conic.WireTransfer

/-!
# Summing losses without requiring simultaneous success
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

theorem tally_strong (hP : Regular P) (hr : 2*R≤r) (s b₀ : ℕ) (p : ℂ) :
    r*b₀ ≤ tally P s r b₀ R p + (r*b₀*(if ¬whole P s (stretch r b₀) p then 1 else 0) +
      2*(r*2890+b₀*slip P s r b₀ p)) := by
  split
  · rw [mul_one];omega
  next hh =>
    have h := not_not.mp hh
    have ht := tally_weak hP s r b₀ p
    obtain ⟨X,hx⟩ := hP.local_conic (h 0 (by unfold stretch;omega))
    by_cases hl : R≤(lamps P X).card
    · have := tally_lift hP h hx hl
      omega
    have hu := tally_small hP h hx
    have he := Nat.mul_le_mul_left b₀ (show 2*(lamps P X).card≤r by omega)
    linarith only [he,ht,hu,Nat.zero_le (tally P s r b₀ R p)]

theorem slip_sum (P : Finset ℂ) (s r b₀ : ℕ) :
    (∑ p∈P,slip P s r b₀ p)=∑ i∈range r,(lost P (b₀+193) (s+i)).card := by
  simp only [slip,lost,card_filter]
  rw [sum_comm]

theorem at_start (hP : Regular P) (hr : 2*R≤r) (s b₀ : ℕ) :
    P.card*(r*b₀) ≤ (∑ p∈P,tally P s r b₀ R p) +
      (r*b₀*(damaged P (stretch r b₀) s).card +
        2*(P.card*(r*2890)+b₀*∑ i∈range r,(lost P (b₀+193) (s+i)).card)) := by
  have h := sum_le_sum (s:=P) fun p _ => tally_strong hP hr s b₀ p
  simp only [sum_add_distrib,←mul_sum,sum_const,smul_eq_mul,slip_sum] at h
  rw [damaged,card_filter]
  rw [mul_left_comm P.card r b₀,mul_left_comm P.card r 2890]
  exact h

end Local

end Wiring

end Directions
