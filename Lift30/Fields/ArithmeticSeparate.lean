/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.ArithmeticReductionTwo

/-!
# Antipodal contacts and pairs of tangents in characteristic two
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

namespace Reduction

variable {v o : ℂ}

theorem antipodal_pencil (ha : Through p x y) (hb : Through p (-x) z) (hc : Through p v w) :
    (y+z)*(v-x)*(w-x)=2*(z-x)*(v*w-x*y) := by
  unfold Through at *
  linear_combination x*(y+z)*(hc-ha) - (v*w-x*y)*(ha-hb)

theorem tangent_pencil (ha : Through p x x) (hb : Through p y y) (hxy : x≠y)
    (hc : Through p v w) : (x+y)*(v+w)=2*(x*y+v*w) := by
  unfold Through at *
  apply mul_left_cancel₀ (sub_ne_zero.mpr hxy)
  linear_combination (v*w-x^2)*(ha-hb) - (x^2-y^2)*(hc-ha)

theorem mod_two_zero {κ : Type} [CommRing κ] [IsDomain κ] (ρ : Integers →+* κ)
    (h₂ : (2:κ)=0) (a b c : Integers) (he : a*b=2*c) :
    ρ a = 0 ∨ ρ b = 0 := by
  have h := congrArg ρ he
  simp only [map_mul,map_ofNat,h₂,zero_mul] at h
  exact mul_eq_zero.mp h

theorem mod_two_add {κ : Type} [CommRing κ] [IsDomain κ] (ρ : Integers →+* κ)
    (h₂ : (2:κ)=0) (hm : Odd m) (hh : 0<2*m)
    (hx : x∈Directions.roots (2*m)) (hy : y∈Directions.roots (2*m))
    (he : ρ (lift hh hx+lift hh hy) = 0) : x=y ∨ x= -y := by
  apply separate ρ h₂ hm hh hx hy
  rw [map_add] at he
  linear_combination he - ρ (lift hh hy)*h₂

theorem opposite (hm : Odd m) (hh : 0<2*m) (ha : Through p x y) (hb : Through p (-x) z)
    (hc : Through p v w) (hx : x∈Directions.roots (2*m)) (hy : y∈Directions.roots (2*m))
    (hz : z∈Directions.roots (2*m)) (hv : v∈Directions.roots (2*m)) (hw : w∈Directions.roots (2*m))
    (h₁ : y≠z) (h₂ : y≠ -z) : (v=x ∨ v= -x) ∨ (w=x ∨ w= -x) := by
  obtain ⟨P,hP,hp⟩ := exists_prime
  let ρ := Ideal.Quotient.mk P
  have ht : (2 : Integers ⧸ P) = 0 := by simpa only [map_ofNat] using (Ideal.Quotient.eq_zero_iff_mem.mpr hp)
  have he : (lift hh hy+lift hh hz)*((lift hh hv-lift hh hx)*(lift hh hw-lift hh hx))=
      2*((lift hh hz-lift hh hx)*(lift hh hv*lift hh hw-lift hh hx*lift hh hy)) := by
    apply Subtype.ext
    simpa only [Subalgebra.coe_mul,Subalgebra.coe_add,Subalgebra.coe_sub,← one_add_one_eq_two,Subalgebra.coe_one,
      coe_lift,mul_assoc] using antipodal_pencil ha hb hc
  rcases mod_two_zero ρ ht _ _ _ he with hu|hu
  · exact False.elim ((mod_two_add ρ ht hm hh hy hz hu).elim h₁ h₂)
  rw [map_mul,map_sub,map_sub,mul_eq_zero,sub_eq_zero,sub_eq_zero] at hu
  exact hu.imp (separate ρ ht hm hh hv hx) (separate ρ ht hm hh hw hx)

theorem tangencies (hm : Odd m) (hh : 0<2*m) (ha : Through p x x) (hb : Through p y y)
    (hc : Through p v w) (hx : x∈Directions.roots (2*m)) (hy : y∈Directions.roots (2*m))
    (hv : v∈Directions.roots (2*m)) (hw : w∈Directions.roots (2*m))
    (h₁ : x≠y) (h₂ : x≠ -y) : v=w ∨ v= -w := by
  obtain ⟨P,hP,hp⟩ := exists_prime
  let ρ := Ideal.Quotient.mk P
  have ht : (2 : Integers ⧸ P) = 0 := by simpa only [map_ofNat] using (Ideal.Quotient.eq_zero_iff_mem.mpr hp)
  have he : (lift hh hx+lift hh hy)*(lift hh hv+lift hh hw)=
      2*(lift hh hx*lift hh hy+lift hh hv*lift hh hw) := by
    apply Subtype.ext
    simpa only [Subalgebra.coe_mul,Subalgebra.coe_add,← one_add_one_eq_two,Subalgebra.coe_one,coe_lift] using tangent_pencil ha hb h₁ hc
  rcases mod_two_zero ρ ht _ _ _ he with hu|hu
  · exact False.elim ((mod_two_add ρ ht hm hh hx hy hu).elim h₁ h₂)
  exact mod_two_add ρ ht hm hh hv hw hu

end Reduction

end External

end Directions.BandGap.Lift.Drop.Gram.Window
