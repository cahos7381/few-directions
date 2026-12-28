module

public import Directions.Conic.WireScaled

/-!
# A conic forced by any large collection of locally well-covered directions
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

def horizon (D : ℕ) := margin (30000000000*D) 120000

theorem covered_mass (hP : Regular P) (hd : 0<D)
    (hq : Quiet P I (horizon D) H)
    (hi : 99*P.card≤100*D*I.card) (hh : 2*10^14*D^2*H≤P.card^2) :
    83*P.card^2 ≤ 100*D*litSquare P (15000000000*D) := by
  have h := hq.pairs hP (R:=15000000000*D) (by omega) (by omega)
  have he := Nat.mul_le_mul_left D h
  have hl := Nat.mul_le_mul_right P.card hi
  have hb := Nat.mul_le_mul_right (D*H) (show 1≤D by omega)
  linarith only [he,hl,hh,hb,Nat.zero_le (P.card^2)]

theorem extract (hP : Regular P) (hd : 0<D) (hn : 0<P.card)
    (hq : Quiet P I (horizon D) H)
    (hi : 99*P.card≤100*D*I.card) (hh : 2*10^14*D^2*H≤P.card^2) :
    ∃ X, Full P X ∧ 2*P.card<3*D*X.card := by
  by_contra! hb
  have hs := scaled_upper hP hb (by omega : 0<15000000000*D)
  have h := covered_mass hP hd hq hi hh
  linarith only [hs,Nat.mul_le_mul_left D h,Nat.mul_pos hd (pow_pos hn 2)]

end Local

end Wiring

end Directions
