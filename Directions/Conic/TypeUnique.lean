module

public import Directions.Conic.TypeSign

/-!
# Affine classification by the step, up to the unavoidable signs
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Shapes

open scoped Classical Pointwise
open Wiring Turn Phase
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v d : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}


def doubleArc (w : ℂ) (n : ℕ) := twinSet w (-1) ((n+1)/2) (n/2)

theorem double_size (hn : 5≤n) (hg : ‖g‖=1) (hd : Distinct (g^2) (n-1)) :
    (doubleArc g n).card=n := by
  have hr : (n+1)/2+n/2=n := by omega
  rw [doubleArc,paired_size hg _ (by omega) (by omega),hr]
  rwa [hr]

theorem single_class (hn : 5≤n) (hw : ‖w‖=1) (hg : ‖g‖=1)
    (hv : Distinct w (2*n-2)) (hd : Distinct g (2*n-2)) :
    affineClass (arc w n)=affineClass (arc g n) ↔ w=g ∨ w=g⁻¹ := by
  constructor
  · apply step_power (e:=1) (by omega) hw hg hd hv (single_unit hw) (single_unit hg)
    · rw [hv.card (unit_ne hw) (by omega)];exact hn
    · simp
    simp
  rintro (h|h)
  · rw [h]
  rw [h]
  exact (inverse_single hg).symm

theorem paired_class (hn : 5≤n) (hw : ‖w‖=1) (hg : ‖g‖=1)
    (hv : Distinct (w^2) (n-1)) (hd : Distinct (g^2) (n-1)) :
    affineClass (doubleArc w n)=affineClass (doubleArc g n) ↔ w^2=g^2 ∨ w^2=(g^2)⁻¹ := by
  refine ⟨?_,paired_of_sq hg (by omega) (by omega)⟩
  have h (x : ℂ) (hx : Distinct (x^2) (n-1)) :
      Distinct (x^2) (2*((n+1)/2)-2) :=
    fun i hi he => hx i hi (by omega)
  apply step_power (n:=(n+1)/2) (e:=2) (by omega) (by rw [norm_pow,hw,one_pow])
    (by rw [norm_pow,hg,one_pow]) (h _ hd) (h _ hv) (paired_unit hw) (paired_unit hg)
  · exact le_trans hn (double_size hn hw hv).symm.le
  · exact square_image (by omega)
  exact square_image (by omega)

end Turn.Shapes

end Directions
