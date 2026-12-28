module

public import Directions.NearMinimum.LowRowsPower

/-!
# No spare value outside the three-divisible case
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace CompleteViews.Floor

open scoped Classical Pointwise ComplexConjugate
open Views Views.Spread Observers LinearBound Corners Board
variable {P : Finset ℂ} {J : Finset ℕ} {T : ℕ → Tri} {n m k t d j l r s : ℕ}
    {X Y A V W R U B Q : Finset ℂˣ} {x y z a b c u v w : ℂˣ}

namespace Charted
variable (h : Charted X A V W)
include h

theorem empty_spare (hs : W.card+3≤X.card) (ha : a∈A) :
    spare X V W a = ∅ := card_eq_zero.mp (by have := h.spare_count ha;omega)

theorem empty_power (hs : W.card+3≤X.card) (j : ℕ) (a) (ha : a∈A) :
    powerSum W j-(a:ℂ)^j*powerSum X j+((a:ℂ)^j)^2*powerSum V j=0 := by
  rw [←h.spare_power ha,h.empty_spare hs ha]
  simp [powerSum]

theorem empty_mass (hs : W.card+3≤X.card) (hn : 6≤X.card) (a) (ha : a∈A) :
    mass W*mass V=(a:ℂ)^(X.card-6)*mass X := by
  have he := h.spare_mass ha
  rw [h.empty_spare hs ha,show mass ∅=1 by simp [mass],mul_one] at he
  apply mul_right_cancel₀ (pow_ne_zero 6 a.ne_zero)
  calc
    _ = mass W*(a:ℂ)^6*mass V := by ring
    _ = _ := he.trans (by rw [mul_right_comm,←pow_add,Nat.sub_add_cancel hn])

theorem two_if_exact (hs : W.card+3≤X.card) (hn : 6≤X.card) (hk : ¬3∣X.card) :
    A.card≤2 := by
  by_contra! hr
  have ht := (force_quad (by rwa [raised_one] : 2<(raised A 1).card) (h.empty_power hs 1)).1
  have he : (raised A 3).card=A.card := by
    apply raised_three (m:=X.card-6) (by omega)
    exact fun _ ha _ hb => mul_right_cancel₀ (mass_ne X)
      ((h.empty_mass hs hn _ ha).symm.trans (h.empty_mass hs hn _ hb))
  exact force_third h.three (by rwa [he] : 2<(raised A 3).card) ht (h.empty_power hs 3)

end Charted

end CompleteViews.Floor

end Directions
