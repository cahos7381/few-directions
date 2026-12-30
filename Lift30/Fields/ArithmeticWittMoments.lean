/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.ArithmeticWittJet

/-!
# Residue polynomials for diagonal and mixed chords
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise

namespace Directions.BandGap.Lift.Drop.Gram.Window

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {F T : PlaneMap} {w x y z g a : ℂ} {u : ℝ}

variable {Q R : Finset ℂ} {c b : ℂ} {k j l : ℕ}

variable {X Y E : Finset ℂ} {i h : ℕ}

variable {A B : Finset ℂ}

open Turn.Shapes Three

variable {α β γ δ : ℝ} {M L H J : Finset ℂ}
variable {S T₀ : Finset ℝ} {f : ℝ → ℂ} {d₀ : Bool}
local notation "φ" => Corona.phase



namespace External
open Chord _root_.Directions.Polar
variable {p : ℂ} {V : Finset ℂ}

namespace Witt
open Reduction
variable {κ : Type} [Field κ] [CharP κ 2] {ρ : Integers →+* κ}
variable {σ : ℂ ≃+* ℂ}
variable {a₀ b₀ c₀ d₁ e₀ v₀ w₀ s₀ t₀ : κ}

def quartic (s b : κ) := b^4+s*b^2+s*(s+1)*b

def twiced (s b : κ) :=
  b^12 + b^8 + b^4*(s^2+s) + b^3*(s^4+s^3+s^2+s) +
    b^2*(s^5+s^4) + b*(s^6+s^4) + s^8+s^7+s^6

theorem diagonal_pos (hx : Red ρ x a₀) (hy : Red ρ y b₀)
    (hu : positive σ x) (hv : positive σ y) :
    Jet ρ σ (x+y) (a₀+b₀) ((a₀+b₀)^3+(a₀+b₀+1)*(a₀*b₀)) := by
  have h := (hu.jet hx).add (hv.jet hy)
  rwa [show a₀*a₀^2+b₀*b₀^2+a₀*b₀=(a₀+b₀)^3+(a₀+b₀+1)*(a₀*b₀) by grind] at h

theorem diagonal_neg (hx : Red ρ x a₀) (hy : Red ρ y b₀)
    (hu : negative σ x) (hv : negative σ y) :
    Jet ρ σ (x+y) (a₀+b₀) ((a₀+b₀)^4+(a₀+b₀)^3+(a₀+b₀)^2+(a₀+b₀+1)*(a₀*b₀)) := by
  have h := (hu.jet hx).add (hv.jet hy)
  rwa [show (a₀*a₀-a₀+1)*a₀^2+(b₀*b₀-b₀+1)*b₀^2+a₀*b₀=
    (a₀+b₀)^4+(a₀+b₀)^3+(a₀+b₀)^2+(a₀+b₀+1)*(a₀*b₀) by grind] at h

set_option maxHeartbeats 800000 in
theorem mixed (hx : Red ρ x a₀) (hy : Red ρ y b₀)
    (hu : positive σ x) (hv : negative σ y) :
    Jet ρ σ (delta σ (x+y)) ((a₀+b₀)^3+quartic (a₀+b₀) b₀) (twiced (a₀+b₀) b₀) := by
  have h := hu.jet hx
  have k := hv.jet hy
  have h' := hu.moved.jet h.moved
  have k' := hv.moved.jet k.moved
  have u := h.mul h'
  have v := (((k.mul k).sub k).add Jet.one).mul k'
  have j := (u.add v).add (h.mul k)
  rw [delta_add,show delta σ x=_ from hu,show delta σ y=_ from hv]
  refine ⟨?_,?_⟩
  · convert j.value using 1
    unfold quartic
    grind
  convert j.change using 1
  unfold twiced
  grind

end Witt

end External

end Directions.BandGap.Lift.Drop.Gram.Window
