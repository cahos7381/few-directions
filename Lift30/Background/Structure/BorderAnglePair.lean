module

public import Lift30.Background.Structure.BorderAngleMotion

/-!
# Tracking the distinguished pair through both choices of row
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Margin

open scoped Classical Pointwise
open Wiring Turn Phase Shapes
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v d : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}
open Real (pi)


def EvenPair (g : ℂ) (q : ℕ) :=
  Near (products (staggered g q)) (-(g^q)) (-(g^q)*g)

def OddPair (w : ℂ) (q : ℕ) :=
  Near (products (punctured w q)) (w^(2*q+3)) (w^(2*q+1))

theorem Ribbon.turn_back (o : Ribbon A g c p q) :
    Near (products A) (c*g^q) (c*g^(q-1)) := by
  have hp := o.len
  have hq := o.short
  exact o.near.reverse (prod_unit o.unit)
    (o.budget.middle (mem_tile.mpr ⟨q-1,by omega,rfl⟩))
    (o.budget.middle (mem_tile.mpr ⟨q,by omega,rfl⟩))

theorem Ribbon.even_pair (o : Ribbon (P.image F) g c q q) (hq : 3≤q) :
    ∃ L : PlaneMap, P.image L=staggered g q ∧ EvenPair g q := by
  have hz := o.cnz
  have h₁ : -g*g^(q-1)=-(g^q) := by rw [neg_mul,←pow_succ',Nat.sub_add_cancel (by omega)]
  have h₂ : -g*g^q=-(g^q)*g := by rw [neg_mul,neg_mul,mul_comm]
  rcases o.offsets hq with ⟨-,h|h⟩|⟨hh,-⟩
  · have ht := (sq_eq_sq_iff_eq_or_eq_neg.mp h).resolve_left (fun he =>
      o.apart (i:=1) (j:=0) (by omega) (by omega) (by rw [he,pow_one,pow_zero,mul_one]))
    have hf : P.image F=staggered g q := by rw [staggered,o.runs,ht]
    have ha := o.near
    rw [hf,ht,h₁,h₂] at ha
    exact ⟨F,hf,ha⟩
  · have ht := (sq_eq_sq_iff_eq_or_eq_neg.mp h).resolve_left (fun he =>
      o.apart (i:=0) (j:=1) (by omega) (by omega) (by rw [←he,pow_one,pow_zero,mul_inv_cancel₀ hz]))
    have hv := swap_runs (p:=q) (q:=q) (g:=g) hz
    rw [←o.runs] at hv
    conv at hv => rhs; rw [ht]
    have ha := spin_close o.unit (inv_ne_zero hz) hv (staggered_unit o.gen) o.near
    have he (x : ℂ) : (c⁻¹)^2*(c*x)= -g*x := by rw [←ht,sq, mul_assoc,inv_mul_cancel_left₀ hz]
    rw [he,he,h₁,h₂] at ha
    rw [image_image] at hv
    exact ⟨F.trans (multiplyBy _ (inv_ne_zero hz)),hv,ha⟩
  omega

theorem flip_index (hg : ‖g‖=1) (hc : ‖c‖=1) (hi : i≤2*q) :
    (g^q)^2*conj (c*g^i)=c⁻¹*g^(2*q-i) := by
  have he : conj c=c⁻¹ := eq_inv_of_mul_eq_one_right (unit_conj hc)
  rw [map_mul,he,mul_left_comm,←pow_mul,mul_comm q,←backward_pow hg hi]

theorem Ribbon.odd_pair (o : Ribbon (P.image F) g c (q+1) q) (hq : 3≤q) :
    ∃ (L : PlaneMap) (w : ℂ), ‖w‖=1 ∧ P.image L=punctured w q ∧ OddPair w q := by
  have hz := o.nz
  rcases o.offsets hq with ⟨hh,-⟩|⟨-,h|h⟩
  · omega
  · have ht : (c/g)^2=g := by rw [div_pow,h];field_simp
    have hv : (c/g)^3=c := by rw [show 3=2+1 by decide,pow_succ,ht,mul_div_cancel₀ _ hz]
    have hf : P.image F=punctured (c/g) q := by rw [punctured,ht,hv,o.runs]
    refine ⟨F,c/g,by rw [norm_div,o.other,o.gen,div_one],hf,?_⟩
    have ha := o.turn_back
    rw [hf] at ha
    rw [OddPair,show 2*q+3=3+2*q by omega,show 2*q+1=3+2*(q-1) by omega,
      pow_add,pow_add,pow_mul,pow_mul,ht,hv]
    exact ha
  have hw : ‖c⁻¹‖=1 := by rw [norm_inv,o.other,inv_one]
  have ht : (c⁻¹)^3=c⁻¹*g := by rw [show 3=2+1 by decide,pow_succ',h]
  have hv := odd_flip (q:=q) o.gen o.other
  rw [←o.runs] at hv
  have hf : (P.image F).image (Symmetry.reflection (g^q))=punctured c⁻¹ q := by
    rw [punctured,h,ht,hv]
  have ha := flip_close o.unit (pow_ne_zero q hz) hf (punctured_unit hw) o.near
  rw [flip_index o.gen o.other (by omega),flip_index o.gen o.other (by omega),
    show 2*q-(q-1)=q+1 by omega,show 2*q-q=q by omega] at ha
  rw [image_image] at hf
  refine ⟨F.trans (Symmetry.reflection (g^q)),c⁻¹,hw,hf,?_⟩
  rw [OddPair,show 2*q+3=2*(q+1)+1 by omega,pow_succ',pow_succ' _ (2*q),
    pow_mul,pow_mul,h]
  exact ha

end Turn.Margin

end Directions
