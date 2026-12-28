module

public import Directions.Reduction.VistaCompare

/-!
# Projective sections, logarithmic identities, and root marking
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open scoped Classical Pointwise
open Wiring Turn Jet
variable {P S : Finset ℂ} {n m i j k h r N : ℕ} {g : ℂ} {F : PlaneMap}


open Vista Polynomial
variable {Q : ℝ[X][X]} {z x y : ℂ}

/-- One real interpolant, with the same degree budget on all affine complex pencils. -/
theorem jamison_bivariate (hp : Regular P) :
    ∃ Q : ℝ[X][X], Vista.Table P Q :=
  Vista.table hp

theorem jamison_perspective (hp : Regular P) (hq : Vista.Table P Q)
    (hx : x ∈ P) (h : x.re ≠ 0) (hz : z.im ≠ 0) :
    (radial Q z).natDegree ≤ 2*((lines P).card-(P.card-1)) ∧
    (radial Q z).eval (eye z x) =
      (x.re:ℂ)^2 * ((rays P).eval (eye z x))^2 / ((derivative (field P z)).eval (eye z x))^2 :=
  ⟨Vista.degree hp hq z, Vista.quotient hp hq hx h hz⟩

theorem jamison_perspective_log (hp : Regular P) (hq : Vista.Table P Q)
    (h : ∀ x ∈ P, x.re ≠ 0) (hx : x ∈ P) (hz : z.im ≠ 0) :
    Real.log (scaleFactor P Q z) +
      ((markedRoots P Q z).map (fun w => Real.log (distTo (eye z x) w))).sum +
      2*(∑ y ∈ P.erase x, Real.log (chord (eye z x) (eye z y))) -
      2*(∑ d ∈ slopeSet P, Real.log (chord (eye z x) d)) =
    2*Real.log (rho z x) :=
  Vista.log_identity hp hq h hx hz

theorem jamison_perspective_mark (hp : Regular P) (hq : Vista.Table P Q)
    (hn : P.Nonempty) (z : ℂ) :
    ∃ g : Option ℂ → ℂ, Vista.Nearest P (eye z) g ∧
      3*P.card ≤ (free P (markedRoots P Q z) g).card+2*(lines P).card+2 ∧
      ∀ x ∈ free P (markedRoots P Q z) g, ∀ w ∈ markedRoots P Q z,
        g w ∈ P ∧ x ≠ g w ∧ chord (eye z x) (eye z (g w)) ≤ 2*distTo (eye z x) w := by
  obtain ⟨g,hg⟩ := assign hn (eye z)
  exact ⟨g,hg,reserve hp hq (card_pos.mpr hn) z g,fun _ hx _ hw => free_sep hg hx hw⟩

end Directions
