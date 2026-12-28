module

public import Directions.Conic.WireLengths

/-!
# The packing bound forces a large conic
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

open Sweep
variable {T : ℕ} {U : Finset (Path P r)} {a₀ a₁ : Path P r}

theorem length_balance (hP : Regular P) (H : Pack U T) (hn : P.card≤2*T*r)
    (hm : (slopeSet P).card≤2*P.card) (ht : 0<T) (hl : T*r≤P.card) (L : ℕ) :
    L*r ≤ 2177088*L^2+13056000*T := by
  obtain ⟨G⟩ := hP.board
  have ha := Nat.mul_le_mul_left L (G.keep_large hP H hn hm ht)
  have hb := Nat.mul_le_mul_left 544 (G.dichotomy hP H ht L)
  have hp := Nat.mul_le_mul_left (L*P.card) hl
  apply Nat.le_of_mul_le_mul_left _ (show 0<P.card*T from mul_pos
    ((mul_pos ht (by have := H.pos;omega)).trans_le hl) ht)
  linarith only [ha,hb,hp]

theorem balance_impossible (hr : 5000000≤r) (ht : 0<T) (he : 10^15*T≤r^2)
    (h : ∀ L : ℕ, L*r ≤ 2177088*L^2+13056000*T) : False := by
  let L := r/5000000
  have hl : 5000000*L≤r := by unfold L;omega
  have hu : r≤10000000*L := by unfold L;omega
  have ha := Nat.mul_le_mul_left L hl
  have hb := Nat.mul_le_mul_right r hu
  linarith only [h L,ha,hb,ht,he,Nat.zero_le (L^2)]

theorem force_by_paths (hP : Regular P) (hm : (slopeSet P).card≤P.card+k)
    (hr : 5000000≤r) (hl : 10^6*r*(k+10)≤P.card) (ht : 36*P.card≤T^2)
    (ht' : 0<T) (he : 10^15*T≤r^2) (hn : P.card≤2*T*r) (hb : T*r≤P.card) :
    ∃ X, Full P X ∧ 2*P.card<3*X.card := by
  by_contra! hh
  obtain ⟨U,H⟩ := packing hP hm (by omega : 16≤r) hl ht hh
  have hm' : (slopeSet P).card≤2*P.card := by nlinarith
  exact balance_impossible hr ht' he (length_balance hP H hn hm' ht' hb)

end Wiring

end Directions
