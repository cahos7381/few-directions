/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.ArithmeticContact

/-!
# Reduction of a polygon of twice odd order in characteristic two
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
abbrev Integers := integralClosure ℤ ℂ

theorem exists_prime : ∃ P : Ideal Integers, P.IsPrime ∧ (2 : Integers) ∈ P := by
  let I : Ideal ℤ := Ideal.span {2}
  have hI : I.IsPrime := (Ideal.span_singleton_prime (by norm_num)).mpr Int.prime_two
  obtain ⟨P,hP,h⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S:=Integers) I
    (by
      intro x hx
      have hv : (algebraMap ℤ Integers) x = 0 := hx
      have hz := (algebraMap ℤ Integers).injective_int (hv.trans (map_zero _).symm)
      exact hz ▸ I.zero_mem)
  have hu : (2:ℤ) ∈ P.under ℤ := by
    rw [h]
    exact Ideal.subset_span (Set.mem_singleton _)
  exact ⟨P,hP,by simpa using (Ideal.mem_under ℤ P).mp hu⟩

def lift (hh : 0<h) (hx : x∈Directions.roots h) : Integers :=
  ⟨x, IsIntegral.of_pow hh (show IsIntegral ℤ (x^h) by
    rw [(mem_roots hh).mp hx]
    exact isIntegral_one)⟩

@[simp]
theorem coe_lift (hh : 0<h) (hx : x∈Directions.roots h) : (lift hh hx : ℂ) = x := rfl

theorem pow_lift (hh : 0<h) (hx : x∈Directions.roots h) : (lift hh hx)^h = 1 := by
  apply Subtype.ext
  simpa using (mem_roots hh).mp hx

variable {κ : Type} [CommRing κ] [IsDomain κ]

theorem reduced_nonzero (ρ : Integers →+* κ) (hh : 0<h) (hx : x∈Directions.roots h) :
    ρ (lift hh hx) ≠ 0 := by
  have he := congrArg ρ (pow_lift hh hx)
  rw [map_pow,map_one] at he
  exact fun hz => zero_ne_one (α:=κ) (by rwa [hz,zero_pow hh.ne'] at he)

theorem separate (ρ : Integers →+* κ) (h₂ : (2:κ)=0) (hm : Odd m)
    (hh : 0<2*m) (hx : x∈Directions.roots (2*m)) (hy : y∈Directions.roots (2*m))
    (he : ρ (lift hh hx) = ρ (lift hh hy)) : x=y ∨ x= -y := by
  let X := (lift hh hx)^2
  let Y := (lift hh hy)^2
  have hp : X^m=Y^m := by
    unfold X Y
    rw [←pow_mul,←pow_mul,pow_lift,pow_lift]
  have hq : ρ X=ρ Y := by unfold X Y;rw [map_pow,map_pow,he]
  by_cases hxy : X=Y
  · apply sq_eq_sq_iff_eq_or_eq_neg.mp
    simpa [X,Y] using congrArg (fun u : Integers => (u:ℂ)) hxy
  have hs := geom_sum₂_mul X Y m
  rw [hp,sub_self] at hs
  have ht := congrArg ρ ((mul_eq_zero.mp hs).resolve_right (sub_ne_zero.mpr hxy))
  simp only [map_zero,map_sum,map_mul,map_pow,hq] at ht
  have ho : (m:κ) = 1 := by
    obtain ⟨k,hk⟩ := hm
    simp [hk,h₂]
  rw [geom_sum₂_self,ho,one_mul] at ht
  have hy' : ρ Y ≠ 0 := by
    unfold Y
    rw [map_pow]
    exact pow_ne_zero _ (reduced_nonzero ρ hh hy)
  exact False.elim (pow_ne_zero _ hy' ht)

end Reduction

end External

end Directions.BandGap.Lift.Drop.Gram.Window
