module

public import Lift30.Background.Rigidity.SharpCoverZero

/-!
# The equality subgroup would have exponent five
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Pressure.Cover

open scoped Classical Pointwise
open Energy Incidence CompleteViews.Rates
variable {G : Type*} [CommGroup G] [DecidableEq G] {A B : Finset G} {x y z : G}
  {k a b n m N u v w h t : ℕ}
variable {c d p q : G} {l i j : ℕ}
variable {H X Y U V : Finset G}
theorem Hollow.exponent (f : Hollow A) (hi : SqInj A) (hc : CubeInj A)
    (hz : z∈restricted A) : z^5=1 := by
  have hn : A.card%3=2 := by
    have h₀ : A.card%3≠0 := f.no_zero hi hc
    have h₁ : A.card%3≠1 := f.no_one hi hc
    omega
  obtain ⟨x,hx,y,hy,-,rfl⟩ := mem_restricted.mp hz
  rw [mul_pow,f.fifth hi hc hn hx,f.fifth hi hc hn hy,one_mul]

theorem Edge.exponent (f : Edge A) (hi : SqInj A) (hc : CubeInj A)
    (hz : z∈restricted A) : z^5=1 := by
  obtain ⟨B,b,-,he⟩ := f.normalize hi
  rw [←he] at hz
  exact b.exponent (by rwa [SqInj,he]) (by rwa [CubeInj,he]) hz

theorem size23 (d : ℕ) : Odd (2*d^2+2*d+1) ∧ ¬3∣(2*d^2+2*d+1) := by
  refine ⟨⟨d^2+d,by ring⟩,?_⟩
  rw [Nat.dvd_iff_mod_eq_zero,sq,Nat.add_mod,Nat.add_mod (2*(d*d)),
    Nat.mul_mod,Nat.mul_mod 2 d,Nat.mul_mod d d]
  rcases show d%3=0 ∨ d%3=1 ∨ d%3=2 by omega with h|h|h <;> rw [h] <;> decide

end Pressure.Cover

end Directions
