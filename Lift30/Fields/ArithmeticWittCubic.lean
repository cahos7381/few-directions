/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.ArithmeticWittMoments

/-!
# The cubic remainder of the second residue equation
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

def leading (s : κ) := (s+1)^3
def middle (s P : κ) := P*(s^2+s+P)
def trailing (s P : κ) := (s+1)*(s^3+s+P^2)

def cubic (s P b : κ) := leading s*b^3+middle s P*b^2+trailing s P*b
def base (s c : κ) :=
  s^8+s^7+s^6 + (s^5+s^4+s^3+s)*c + (s^2+1)*c^2 + c^3

def rest (s c b : κ) :=
  b^8+b^6*s+b^5*(s^2+s)+b^4*(s^2+c+1)+(b^2+b)*(s^4+s^3+s^2+s)+
    s^5+s^4+s^3+s+s^2*c+c^2+c

theorem division (s P b : κ) :
    twiced s b = (quartic s b-(s+1)*P)*rest s ((s+1)*P) b +
      s*(s+1)^2*cubic s P b + base s ((s+1)*P) := by
  unfold twiced quartic rest cubic leading middle trailing base
  grind

theorem reduce (hs : s₀≠0) (hu : s₀+1≠0)
    (ha : quartic s₀ a₀=(s₀+1)*t₀) (hb : quartic s₀ b₀=(s₀+1)*t₀)
    (hc : twiced s₀ a₀=twiced s₀ b₀) : cubic s₀ t₀ a₀=cubic s₀ t₀ b₀ := by
  rw [division s₀ t₀ a₀,division s₀ t₀ b₀,ha,hb,sub_self,zero_mul,zero_mul,zero_add,zero_add] at hc
  exact mul_left_cancel₀ (mul_ne_zero hs (pow_ne_zero _ hu)) (add_right_cancel hc)

section
omit [CharP κ 2]

theorem cubic_pair (hne : a₀≠b₀) (he : cubic s₀ t₀ a₀=cubic s₀ t₀ b₀) :
    leading s₀*(a₀^2+a₀*b₀+b₀^2)+middle s₀ t₀*(a₀+b₀)+trailing s₀ t₀=0 := by
  apply (mul_eq_zero.mp (show (a₀-b₀)*_=0 from ?_)).resolve_left (sub_ne_zero.mpr hne)
  unfold cubic at he
  linear_combination he

theorem cubic_three (hab : a₀≠b₀) (hac : a₀≠c₀) (hbc : b₀≠c₀)
    (he : cubic s₀ t₀ a₀=cubic s₀ t₀ b₀)
    (hf : cubic s₀ t₀ a₀=cubic s₀ t₀ c₀) :
    leading s₀*(a₀+b₀+c₀)+middle s₀ t₀=0 := by
  have hu := cubic_pair hab he
  have hv := cubic_pair hac hf
  apply (mul_eq_zero.mp (show (b₀-c₀)*_=0 from ?_)).resolve_left (sub_ne_zero.mpr hbc)
  linear_combination hu-hv

theorem cubic_three_unique (hs : s₀+1≠0)
    (hab : a₀≠b₀) (hac : a₀≠c₀) (hbc : b₀≠c₀) (had : a₀≠d₁) (hbd : b₀≠d₁)
    (he : cubic s₀ t₀ a₀=cubic s₀ t₀ b₀)
    (hf : cubic s₀ t₀ a₀=cubic s₀ t₀ c₀)
    (hg : cubic s₀ t₀ a₀=cubic s₀ t₀ d₁) : c₀=d₁ := by
  have hu := cubic_three hab hac hbc he hf
  have hv := cubic_three hab had hbd he hg
  apply mul_left_cancel₀ (show leading s₀ ≠ 0 from pow_ne_zero _ hs)
  linear_combination hu-hv

end

theorem quartic_pair (hne : a₀≠b₀) (he : quartic s₀ a₀=quartic s₀ b₀) :
    (a₀+b₀)^3+s₀*(a₀+b₀)+s₀*(s₀+1)=0 := by
  apply (mul_eq_zero.mp (show (a₀-b₀)*_=0 from ?_)).resolve_left (sub_ne_zero.mpr hne)
  unfold quartic at he
  grind

theorem quartic_three (hab : a₀≠b₀) (hac : a₀≠c₀) (hbc : b₀≠c₀)
    (he : quartic s₀ a₀=quartic s₀ b₀)
    (hf : quartic s₀ a₀=quartic s₀ c₀) :
    s₀=a₀^2+b₀^2+c₀^2+a₀*b₀+a₀*c₀+b₀*c₀ := by
  have hu := quartic_pair hab he
  have hv := quartic_pair hac hf
  apply mul_left_cancel₀ (sub_ne_zero.mpr hbc)
  grind

theorem exclude_three (hab : a₀≠b₀) (hac : a₀≠c₀) (hbc : b₀≠c₀)
    (he : quartic s₀ a₀=quartic s₀ b₀)
    (hf : quartic s₀ a₀=quartic s₀ c₀)
    (hu : cubic s₀ t₀ a₀=cubic s₀ t₀ b₀)
    (hv : cubic s₀ t₀ a₀=cubic s₀ t₀ c₀) : t₀=0 ∨ t₀+s₀+1=0 := by
  have hx := cubic_three hab hac hbc hu hv
  have hy := cubic_pair hab hu
  have hz := quartic_three hab hac hbc he hf
  have hm : leading s₀*trailing s₀ t₀+(middle s₀ t₀)^2+s₀*(leading s₀)^2=0 := by
    grind
  apply mul_eq_zero.mp
  apply sq_eq_zero_iff.mp
  unfold leading middle trailing at hm
  grind

end Witt

end External

end Directions.BandGap.Lift.Drop.Gram.Window
