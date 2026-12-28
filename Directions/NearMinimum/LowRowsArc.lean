module

public import Directions.NearMinimum.TriangleSpectrum

/-!
# Sending a finite part of either real parameter group into the circle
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

open Approximation

variable {G : Type*} [CommGroup G] {α : Type*}

theorem narrow_turn (S : Finset α) (f : α → ℝ) :
    ∃ b : ℝ, ∀ x∈S, ∀ y∈S, Approximation.turn (f x / b)=Approximation.turn (f y / b) → f x=f y := by
  let L := ∑ x∈S, |f x|
  let b := 2*L+1
  have hl : 0≤L := sum_nonneg fun _ _ => abs_nonneg _
  have hb : 0<b := by unfold b;linarith
  have hu (x) (hx : x∈S) : -1/2 < f x/b ∧ f x/b < 1/2 := by
    have ht : |f x|≤L := single_le_sum (f:=fun x => |f x|) (fun _ _ => abs_nonneg _) hx
    rw [abs_le] at ht
    rw [lt_div_iff₀ hb,div_lt_iff₀ hb]
    unfold b
    constructor <;> linarith
  refine ⟨b,?_⟩
  intro x hx y hy he
  obtain ⟨k,hk⟩ := turn_eq.mp he
  have h₁ := hu x hx
  have h₂ := hu y hy
  have h₃ : -1 < (k:ℝ) ∧ (k:ℝ) < 1 := by constructor <;> linarith
  have h₄ : (-1:ℤ)<k ∧ k<1 := by exact_mod_cast h₃
  rw [show k=0 by omega,Int.cast_zero,add_zero] at hk
  exact (div_left_inj₀ hb.ne').mp hk

theorem unit_turn (b : ℝ) : ‖Approximation.turn b‖=1 := by
  simp [Approximation.turn,Complex.norm_exp]

def signed (x : ℝˣ) : ℂ := ((x:ℝ) / |(x:ℝ)| : ℝ)

theorem signed_unit (x : ℝˣ) : ‖signed x‖=1 := by
  simp [signed,norm_real,Real.norm_eq_abs,abs_abs]

theorem signed_mul (x y : ℝˣ) : signed (x*y)=signed x * signed y := by
  simp only [signed,Units.val_mul,abs_mul,←ofReal_mul,div_mul_div_comm]

theorem signed_sq (x : ℝˣ) : signed x * signed x=1 := by
  unfold signed
  rw [←ofReal_mul,←sq,div_pow,sq_abs,div_self (pow_ne_zero _ x.ne_zero),ofReal_one]

def twist (b : ℝ) (x : ℝˣ) := signed x * Approximation.turn (Real.log (x:ℝ)/b)

theorem twist_unit (b : ℝ) (x : ℝˣ) : ‖twist b x‖=1 :=
  by rw [twist,norm_mul,signed_unit,unit_turn,mul_one]

theorem twist_mul (b : ℝ) (x y : ℝˣ) : twist b (x*y)=twist b x * twist b y := by
  simp only [twist,signed_mul,Units.val_mul,Real.log_mul x.ne_zero y.ne_zero,add_div,turn_add]
  ac_rfl

theorem twist_sq (b : ℝ) (x : ℝˣ) :
    twist b x * twist b x = Approximation.turn ((2*Real.log (x:ℝ))/b) := by
  rw [twist,mul_mul_mul_comm,signed_sq,one_mul,two_mul,add_div,turn_add]

end CompleteViews.Floor

end Directions
