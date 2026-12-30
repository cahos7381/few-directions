module

public import Lift30.Background.Structure.BorderOrderModels

/-!
# Bijections with the finite affine classes including both directions of realization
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
    {h n m i j k l p q r e f N H J : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}
open Real (pi)


theorem shift_bij (hq : 3≤q) (hN : 4*q-2<N) :
    Set.BijOn (shiftClass q N) ↑(shiftKeys q N) (classes (2*q) N) := by
  have hn : 0<N := by omega
  refine ⟨fun _ => shift_model hq hN,?_,?_⟩
  · intro i hi j hj he
    obtain ⟨-,-,hd,hw⟩ := shift_data hq hN hi
    obtain ⟨-,-,hd',hw'⟩ := shift_data hq hN hj
    exact same_index hn (shift_key.mp hi).2.2.1.le (shift_key.mp hj).2.2.1.le
      ((early_class (base_unit hn i) (base_unit hn j) hq hd hd' hw hw').mp he)
  rintro C ⟨P,hp,ho,he,rfl⟩
  rcases ho.windows (by omega) with ⟨F,g,r,hr,hg,hd,hw,ha⟩|⟨F,g,r,hr,-⟩
  · have hv : r=q := by omega
    subst r
    obtain ⟨he',ht⟩ := (staggered_minimum (by omega) (by omega) hg ha hn).mp he
    obtain ⟨i,hi,hh⟩ := shift_get hq hN he' ht hw
    have hd' := (shift_data hq hN hi).2.2.1
    have hc := (staggered_class hg (base_unit hn i) hq hd hd').mpr (hh.imp_right Or.inl)
    exact ⟨i,hi,((affineClass_eq_iff.mpr ⟨F,ha⟩).trans hc).symm⟩
  omega

theorem hole_bij (hq : 3≤q) (hN : 4*q<N) :
    Set.BijOn (holeClass q N) ↑(holeKeys q N) (classes (2*q+1) N) := by
  have hn : 0<N := by omega
  refine ⟨fun _ => hole_model hq hN,?_,?_⟩
  · intro i hi j hj he
    obtain ⟨-,hd,-⟩ := hole_data hN hi
    obtain ⟨-,hd',-⟩ := hole_data hN hj
    exact same_index hn (hole_key.mp hi).2.1.le (hole_key.mp hj).2.1.le
      ((jamison_missing_class (base_unit hn i) (base_unit hn j) hq hd hd').mp he)
  rintro C ⟨P,hp,ho,he,rfl⟩
  rcases ho.windows (by omega) with ⟨F,g,r,hr,-⟩|⟨F,g,r,hr,hg,hd,hw,ha⟩
  · omega
  have hv : r=q := by omega
  subst r
  have ht := (punctured_minimum (by omega) (by omega) hg ha hn).mp he
  obtain ⟨i,hi,hh⟩ := hole_get hq hN ht hw
  have hd' := (hole_data hN hi).2.1
  have hc := (punctured_class hg (base_unit hn i) hq hd hd').mpr hh
  exact ⟨i,hi,((affineClass_eq_iff.mpr ⟨F,ha⟩).trans hc).symm⟩

end Turn.Margin

end Directions
