/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Boundary.BoundaryPowers

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace Boundary

/-! The excess over the selected line is nearly linear, in the sense
of every fixed exponent below one, outside the two geometric models. -/

variable {P : Finset ℂ} {x y : ℂ} {k r e : ℕ}

theorem direction_power (hp : ¬Collinear ℝ (P : Set ℂ))
    (hx : x∈P) (hy : y∈P) (hn : x≠y)
    (hk : (sectionLine P x y).card=k) (hr : P.card-k=r)
    (he : (lines P).card≤k+e+1) (h : ¬Pattern P x y) (p : ℕ) :
    k^p*r ≤ (factor p*e)^(p+1) := by
  obtain ⟨A,S,D,h₀,ha,hs,hd⟩ := alternatives hp hx hy hn h
  rw [hk] at ha hs
  rw [hr] at hs
  have h₁ := three_points h₀.noncol
  have h₂ := jamison_ungar hp
  have hm : S.card ≤ 3*e := by omega
  have hu := common_power h₀ (by omega : D.card ≤ A.card+e) hm p
  rwa [ha,hs] at hu

theorem direction_gap (hp : ¬Collinear ℝ (P : Set ℂ))
    (hx : x∈P) (hy : y∈P) (hn : x≠y) (h : ¬Pattern P x y) (p : ℕ) :
    let k := (sectionLine P x y).card
    let m := (lines P).card
    k^p * (P.card-k) ≤ (factor p * (m-k-1))^(p+1) :=
  direction_power hp hx hy hn rfl rfl (e:=(lines P).card-(sectionLine P x y).card-1)
    (by omega) h p

theorem power_cover (hp : ¬Collinear ℝ (P : Set ℂ))
    (hx : x∈P) (hy : y∈P) (hn : x≠y)
    (hk : (sectionLine P x y).card=k) (hr : P.card-k=r)
    (he : (lines P).card≤k+e+1) (p : ℕ)
    (hl : (factor p*e)^(p+1)<k^p*r) : Pattern P x y :=
  by_contra fun hh => hl.not_ge (direction_power hp hx hy hn hk hr he hh p)

end Boundary

end Directions.Critical
