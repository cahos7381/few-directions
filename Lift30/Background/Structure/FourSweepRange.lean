module

public import Lift30.Background.Structure.FourSweepOpposite

/-!
# Constructing all interior even budgets at all larger even orders
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Critical

open scoped Classical Pointwise
open Wiring Turn Phase Signed Turn.Petals Turn.Shapes
variable {P Q S V R : Finset ℂ} {F L : PlaneMap}
    {A B C X Y H U W T : Finset ℂˣ} {x y z p q a b c d w v t u s : ℂˣ}
    {g α β : ℂ} {i j k l h n m N r : ℕ}


open Turn.Margin

theorem opposite_certificate (hk : 3≤k) (hh : 2*k-1≤h) (hu : Even j) (hl : 2≤j)
    (ht : j+6≤4*k) : Certificate (doubleArc (base (2*h)) (2*k)) j := by
  obtain ⟨t,hr⟩ := hu
  by_cases he : j%4=0
  · let i := k-1-j/4
    have he' : 4*(k-i-1)=j := by unfold i;omega
    rw [←he']
    exact double_inside hk hh rfl (by unfold i;omega) (by unfold i;omega)
  let i := k-(j+6)/4
  have he' : 4*(k-i)-6=j := by unfold i;omega
  rw [←he']
  exact double_between hk hh rfl (by unfold i;omega)

theorem opposite_realized (hn : 5≤n) (he : Even n) (hN : 2*n-2≤N) (hv : Even N)
    (hu : Even j) (hl : 2≤j) (ht : j+6≤2*n) : Realized n (2*n-4) j N := by
  obtain ⟨k,hk⟩ := he
  obtain ⟨h,hh⟩ := hv
  rw [show n=2*k by omega,show N=2*h by omega]
  have hm : 3≤k := by omega
  have hs : 2*k-1≤h := by omega
  have hp : 0<2*h := by omega
  have hg := base_prim hp
  let g := base (2*h)
  have hu' : UnitSet (doubleArc g (2*k)) := Shapes.paired_unit (hg.norm'_eq_one hp.ne')
  have ht' := twin_trial hm hs hg
  have hc : (doubleArc g (2*k)).card=2*k := by rw [double_is_paired];exact ht'.size
  have ho : ExactOrder (doubleArc g (2*k)) (2*h) := by
    rw [double_is_paired]
    have hf : FitsOrder (pairedArc g k) (2*h) := ⟨AffineEquiv.refl _ _,by
      rw [show (pairedArc g k).image (AffineEquiv.refl ℝ ℂ)=pairedArc g k from image_id];exact ht'.sub⟩
    refine ⟨hp,fun l hl' => ⟨?_,hf.more hp hl'⟩⟩
    rintro ⟨L,hL⟩
    exact need_factor hl' (by rw [ht'.size];omega)
      (by rw [double_is_paired] at hu';exact hu') hg ht'.one ht'.next hL
  obtain ⟨F,hx,hf⟩ := (opposite_certificate hm hs hu hl (by omega)).realize hu'
  have hE := exact_image ho F
  exact ⟨_,by rw [card_image_of_injective _ F.injective,hc],hE.fits.ellipse hE.1,hx,
    by rw [card_lines_affine,card_lines,double_is_paired];exact ht'.count,hf,hE⟩

theorem four_same (hn : 5≤n) : Realized n (2*n-4) 4 (2*n-4) := by
  exact realized_polygon hn (by omega) (by omega) (k:=1) (by omega)

end Turn.Critical

end Directions
