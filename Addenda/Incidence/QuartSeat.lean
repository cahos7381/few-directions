module

public import Addenda.Incidence.QuartScarce

/-!
# At a fixed contact, radius determines the axis up to conjugation
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners Trim LinearBound
open scoped Classical

namespace Quartic

open Generic Tangencies Spectrum
variable {P O A B X Y Z U : Finset ℂ} {n h k d m j : ℕ} {p q r u v w x y z t : ℂ}
variable {e f : ℂ → ℤ} {F T : Finset (Finset ℂ)} {D : Set (Finset ℂ)}

open Chord

def atOne (q : ℂ) := Spectrum.meet q 1 1
def seat (h : ℕ) (q : ℂ) := affineClass (Twin.config h (atOne q))

theorem place (hu : u ≠ 0) (ht : Touch u 1) : atOne (code u) = u :=
  solve ht hu (by norm_num)

theorem on_one (ht : Touch u 1) : u.re = 1 := by
  simpa using (contact (by simp : ‖(1 : ℂ)‖=1)).mp ht

theorem twin_points (ht : Touch u 1) (hs : Touch v 1) (he : ‖u‖ = ‖v‖) :
    u=v ∨ u=conj v := by
  have hr := (on_one ht).trans (on_one hs).symm
  have hi : u.im^2 = v.im^2 := by
    have h₁ := NormalConic.norm_sq_xy u
    rw [he,hr,NormalConic.norm_sq_xy v] at h₁
    linarith only [h₁]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hi with h|h
  · exact Or.inl (Complex.ext hr h)
  exact Or.inr (Complex.ext hr h)

theorem conj_code (u : ℂ) : code (conj u) = conj (code u) := by simp [code]

theorem same_seat (hh : 7 ≤ h) (hu : u ≠ 0) (hv : v ≠ 0) (ht : Touch u 1) (hs : Touch v 1)
    (ho : ‖u‖ ≠ 1) (he : seat h (code u) = seat h (code v)) :
    code u = code v ∨ code u = conj (code v) := by
  rw [seat,seat,place hu ht,place hv hs] at he
  rcases twin_points ht hs (same_radius hh ho he) with rfl|rfl
  · exact Or.inl rfl
  exact Or.inr (conj_code _)

def images (h : ℕ) := (genericSets h).image fun X => code (axis X)
def examples (h : ℕ) := (images h).image (seat h)

end Quartic

end Trace

end Directions
