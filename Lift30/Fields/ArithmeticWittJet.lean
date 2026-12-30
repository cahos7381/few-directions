/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.ArithmeticWittResidue

/-!
# Two successive differences under the squaring automorphism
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

/-- We use the plus sign, so the reduced sum has the simple extra term xy. -/
def delta (σ : ℂ ≃+* ℂ) (x : ℂ) := (σ x + x^2)/2

theorem delta_add (σ : ℂ ≃+* ℂ) (x y : ℂ) :
    delta σ (x+y) = delta σ x + delta σ y + x*y := by
  unfold delta
  rw [map_add]
  ring

theorem delta_mul (σ : ℂ ≃+* ℂ) (x y : ℂ) :
    delta σ (x*y) = 2*(delta σ x*delta σ y) - x^2*delta σ y - y^2*delta σ x + x^2*y^2 := by
  unfold delta
  rw [map_mul]
  ring

theorem delta_sub (σ : ℂ ≃+* ℂ) (x y : ℂ) :
    delta σ (x-y) = delta σ x - delta σ y - x*y + y^2 := by
  unfold delta
  rw [map_sub]
  ring

structure Jet (ρ : Integers →+* κ) (σ : ℂ ≃+* ℂ) (x : ℂ) (a b : κ) : Prop where
  value : Red ρ x a
  change : Red ρ (delta σ x) b

namespace Jet

omit [CharP κ 2] in
theorem one : Jet ρ σ 1 1 1 := by
  have hd : delta σ 1=1 := by simp [delta]
  exact ⟨Red.one,by rw [hd];exact Red.one⟩

omit [CharP κ 2] in
theorem add (ha : Jet ρ σ x a₀ b₀) (hb : Jet ρ σ y c₀ d₁) :
    Jet ρ σ (x+y) (a₀+c₀) (b₀+d₁+a₀*c₀) := by
  refine ⟨ha.value.add hb.value,?_⟩
  rw [delta_add]
  exact (ha.change.add hb.change).add (ha.value.mul hb.value)

omit [CharP κ 2] in
theorem sub (ha : Jet ρ σ x a₀ b₀) (hb : Jet ρ σ y c₀ d₁) :
    Jet ρ σ (x-y) (a₀-c₀) (b₀-d₁-a₀*c₀+c₀^2) := by
  refine ⟨ha.value.sub hb.value,?_⟩
  rw [delta_sub]
  exact ((ha.change.sub hb.change).sub (ha.value.mul hb.value)).add (hb.value.pow 2)

theorem mul (ha : Jet ρ σ x a₀ b₀) (hb : Jet ρ σ y c₀ d₁) :
    Jet ρ σ (x*y) (a₀*c₀) (0-a₀^2*d₁-c₀^2*b₀+a₀^2*c₀^2) := by
  refine ⟨ha.value.mul hb.value,?_⟩
  rw [delta_mul]
  have h := Red.two_zero.mul (ha.change.mul hb.change)
  rw [zero_mul] at h
  exact ((h.sub ((ha.value.pow 2).mul hb.change)).sub ((hb.value.pow 2).mul ha.change)).add
    ((ha.value.pow 2).mul (hb.value.pow 2))

theorem moved (ha : Jet ρ σ x a₀ b₀) : Red ρ (σ x) (a₀^2) := by
  have h := (Red.two_zero.mul ha.change).sub (ha.value.pow 2)
  rw [show 2*delta σ x-x^2=σ x by unfold delta;ring,
    show (0:κ)*b₀-a₀^2=a₀^2 by grind] at h
  exact h

theorem from_relation (ha : Red ρ x a₀) (hb : Red ρ y b₀)
    (he : delta σ x=y*σ x) : Jet ρ σ x a₀ (b₀*a₀^2) := by
  have hd : (2*y-1)*σ x=x^2 := by
    unfold delta at he
    linear_combination -2*he
  have h := (Red.two_zero.mul hb).sub Red.one
  rw [show (0:κ)*b₀-1=1 by grind] at h
  have hn := h.nonzero one_ne_zero
  have hk := (h.inv one_ne_zero).mul (ha.pow 2)
  rw [←hd,inv_mul_cancel_left₀ hn,inv_one,one_mul] at hk
  exact ⟨ha,by rw [he];exact hb.mul hk⟩

end Jet

def positive (σ : ℂ ≃+* ℂ) (x : ℂ) := delta σ x=x*σ x
def negative (σ : ℂ ≃+* ℂ) (x : ℂ) := delta σ x=(x*x-x+1)*σ x

theorem positive.jet (h : positive σ x) (ha : Red ρ x a₀) : Jet ρ σ x a₀ (a₀*a₀^2) :=
  Jet.from_relation ha ha h

theorem negative.jet (h : negative σ x) (ha : Red ρ x a₀) :
    Jet ρ σ x a₀ ((a₀*a₀-a₀+1)*a₀^2) :=
  Jet.from_relation ha (((ha.mul ha).sub ha).add Red.one) h

theorem positive.moved (h : positive σ x) : positive σ (σ x) := by
  unfold positive delta at *
  simpa only [map_add,map_mul,map_div₀,map_pow,map_ofNat] using congrArg σ h

theorem negative.moved (h : negative σ x) : negative σ (σ x) := by
  unfold negative delta at *
  simpa only [map_add,map_mul,map_sub,map_div₀,map_pow,map_ofNat,map_one] using congrArg σ h

end Witt

end External

end Directions.BandGap.Lift.Drop.Gram.Window
