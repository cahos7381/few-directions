module

public import Lift30.Background.Groups.BoundedCoverCrossings

/-!
# An arithmetic restriction on the loss at a cyclic boundary
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Pressure.Cover

open scoped Classical Pointwise
open Energy Incidence CompleteViews.Rates Turn Turn.Shapes
variable {A B H U : Finset ℂˣ} {x y z p : ℂˣ} {P : Finset ℂ}
  {k a b n m N u v w h t l i j : ℕ}
theorem Centered.balance (bnd : Centered A 2) (hh : 0<h) (he : restricted A=cyc (2*h)) :
    (lowerHalf A h).card*(upperHalf A h).card=h := by
  have hs := crossing_formula hh (bnd.sub.trans he.subset) he
  have hv : ∑ z∈dark h, excess A z=0 := by
    refine sum_eq_zero fun z hz => Nat.eq_zero_of_not_pos (fun hv => ?_)
    apply (mem_sdiff.mp hz).2
    rw [bnd.focus.only hv]
    exact (cyc_group hh).one_mem
  rw [mul_assoc,hv] at hs
  omega

theorem color_arithmetic (hs : a+b=2*l+4) (he : a*b=l*l+3*l+3)
    (hd : ¬3∣2*(a*b)) : l%3=2 := by
  have hu := congrArg (·%3) hs
  have hv := congrArg (·%3) he
  rw [Nat.add_mod a, Nat.add_mod (2*l), Nat.mul_mod 2] at hu
  rw [Nat.mul_mod a, Nat.add_mod (l*l+3*l),Nat.add_mod (l*l),Nat.mul_mod l,Nat.mul_mod 3] at hv
  rw [Nat.dvd_iff_mod_eq_zero,Nat.mul_mod 2,Nat.mul_mod a] at hd
  have ha : a%3≤2 := by omega
  have hb : b%3≤2 := by omega
  have hl : l%3≤2 := by omega
  interval_cases l%3 <;> interval_cases a%3 <;> interval_cases b%3 <;> omega

theorem Centered.even_mod (bnd : Centered A 2) (hh : 0<h) (he : restricted A=cyc (2*h)) :
    lost A%3=2 := by
  have hp : 0<2*h := by omega
  have h₁ := bnd.no_three hp he
  have h₂ := budget A
  have h₃ := bnd.balance hh he
  have h₄ := bnd.size
  rw [he,cyc_card hp] at h₂
  refine color_arithmetic ((halves A h).trans (by omega)) ?_ (by rwa [h₃])
  rw [h₃]
  nlinarith [congrArg (·^2) h₄]

theorem Centered.odd_mod (bnd : Centered A 1) (hp : 0<N) (he : restricted A=cyc N) :
    lost A%3=2 := by
  have h₁ := bnd.no_three hp he
  have h₂ := budget A
  have h₃ := bnd.size
  rw [he,cyc_card hp] at h₂
  have h₄ : N=2*(lost A*lost A)+4*lost A+3 := by nlinarith [congrArg (·^2) h₃]
  rw [Nat.dvd_iff_mod_eq_zero,h₄,Nat.add_mod (2*_+_),Nat.add_mod (2*_),
    Nat.mul_mod 2,Nat.mul_mod 4,Nat.mul_mod (lost A)] at h₁
  have : lost A%3≤2 := by omega
  interval_cases lost A%3 <;> omega

end Pressure.Cover

end Directions
