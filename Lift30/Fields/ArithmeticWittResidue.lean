/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.ArithmeticEight
public import Lift30.Torsion.FuGalois

/-!
# Reducing quotients of integral numbers away from the chosen prime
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

/-- Reduction on the localization of the algebraic integers at the chosen ideal. -/
def Red (ρ : Integers →+* κ) (x : ℂ) (a : κ) : Prop :=
  ∃ r t : Integers, ρ t≠0 ∧ x*(t:ℂ)=r ∧ a*ρ t=ρ r

theorem two : (2:κ)=0 := by
  simpa using (CharP.charP_iff_prime_eq_zero (R:=κ) Nat.prime_two).mp inferInstance

namespace Red

section
omit [CharP κ 2]

theorem integral (r : Integers) : Red ρ r (ρ r) :=
  ⟨r,1,by simp,by simp,by simp⟩

theorem zero : Red ρ 0 0 := by simpa using (integral (ρ:=ρ) 0)
theorem one : Red ρ 1 1 := by simpa using (integral (ρ:=ρ) 1)

theorem unique (ha : Red ρ x a₀) (hb : Red ρ x b₀) : a₀=b₀ := by
  obtain ⟨r,u,hu,hx,ha⟩ := ha
  obtain ⟨s,v,hv,hy,hb⟩ := hb
  have he : r*v=s*u := by
    apply Subtype.ext
    simp only [Subalgebra.coe_mul,←hx,←hy]
    ring
  have hf := congrArg ρ he
  rw [map_mul,map_mul,←ha,←hb] at hf
  apply mul_right_cancel₀ (mul_ne_zero hu hv)
  linear_combination hf

theorem eq (ha : Red ρ x a₀) (hb : Red ρ y b₀) (he : x=y) : a₀=b₀ := by
  subst y
  exact ha.unique hb

theorem add (ha : Red ρ x a₀) (hb : Red ρ y b₀) : Red ρ (x+y) (a₀+b₀) := by
  obtain ⟨r,u,hu,hx,ha⟩ := ha
  obtain ⟨s,v,hv,hy,hb⟩ := hb
  refine ⟨r*v+s*u,u*v,by rw [map_mul];exact mul_ne_zero hu hv,?_,?_⟩
  · simp only [Subalgebra.coe_mul,Subalgebra.coe_add,←hx,←hy]
    ring
  simp only [map_mul,map_add,←ha,←hb]
  ring

theorem mul (ha : Red ρ x a₀) (hb : Red ρ y b₀) : Red ρ (x*y) (a₀*b₀) := by
  obtain ⟨r,u,hu,hx,ha⟩ := ha
  obtain ⟨s,v,hv,hy,hb⟩ := hb
  refine ⟨r*s,u*v,by rw [map_mul];exact mul_ne_zero hu hv,?_,?_⟩
  · simp only [Subalgebra.coe_mul,←hx,←hy]
    ring
  simp only [map_mul,←ha,←hb]
  ring

theorem sub (ha : Red ρ x a₀) (hb : Red ρ y b₀) : Red ρ (x-y) (a₀-b₀) := by
  obtain ⟨r,u,hu,hx,ha⟩ := ha
  obtain ⟨s,v,hv,hy,hb⟩ := hb
  refine ⟨r*v-s*u,u*v,by rw [map_mul];exact mul_ne_zero hu hv,?_,?_⟩
  · simp only [Subalgebra.coe_mul,Subalgebra.coe_sub,←hx,←hy]
    ring
  simp only [map_mul,map_sub,←ha,←hb]
  ring

theorem inv (ha : Red ρ x a₀) (hn : a₀≠0) : Red ρ (x⁻¹) (a₀⁻¹) := by
  have hx' : x≠0 := fun e => hn (ha.eq Red.zero e)
  obtain ⟨r,u,hu,hx,ha⟩ := ha
  exact ⟨u,r,ha ▸ mul_ne_zero hn hu,by rw [←hx,inv_mul_cancel_left₀ hx'],
    by rw [←ha,inv_mul_cancel_left₀ hn]⟩

theorem pow (ha : Red ρ x a₀) (j : ℕ) : Red ρ (x^j) (a₀^j) := by
  induction j with
  | zero => simpa using (one (ρ:=ρ))
  | succ j ih => simpa only [pow_succ] using ih.mul ha

theorem nonzero (ha : Red ρ x a₀) (hn : a₀≠0) : x≠0 :=
  fun e => hn (ha.eq Red.zero e)

end

theorem two_zero : Red ρ 2 0 := by
  simpa only [one_add_one_eq_two,two (κ:=κ)] using (one (ρ:=ρ)).add one

theorem neg_one : Red ρ (-1) 1 := by
  have h : (0:κ)-1=1 := by grind
  simpa only [h,zero_sub] using (zero (ρ:=ρ)).sub one

end Red

theorem choose_residue (P : Prop)
    (h : ∀ {κ : Type} [Field κ] [CharP κ 2], (Integers →+* κ) → P) : P := by
  obtain ⟨I,hI,hi⟩ := exists_prime
  obtain ⟨M,hM,hm⟩ := Ideal.exists_le_maximal I hI.ne_top
  let _ : Field (Integers ⧸ M) := Ideal.Quotient.field M
  have h₂ : (2 : Integers ⧸ M)=0 := by
    simpa only [map_ofNat] using (Ideal.Quotient.eq_zero_iff_mem.mpr (hm hi))
  have : CharP (Integers ⧸ M) 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by simpa)
  exact h (Ideal.Quotient.mk M)

end Witt

end External

end Directions.BandGap.Lift.Drop.Gram.Window
