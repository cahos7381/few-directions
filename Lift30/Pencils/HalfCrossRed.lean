/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Pencils.HalfReduction

/-!
# Cross ratios commute with the signed square map after reduction
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace HalfFan
namespace Residue
open _root_.Directions.Torsion Fu

open IsLocalRing

def Ratio {K : Type*} [Field K] (x y z w x' y' z' w' : K) : Prop :=
  (x-z)*(y-w)*((x'-w')*(y'-z'))=(x'-z')*(y'-w')*((x-w)*(y-z))

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {v : Valuation ℂ Γ}
    {a b c d x y z w x' y' z' w' s : ℂ} {F G : Form}

private theorem transfer (hf : F.Proper) (hg : G.Proper) (hs : s≠0)
    (ha : F.Holds a x) (hb : F.Holds b y) (hc : F.Holds c z) (hd : F.Holds d w)
    (ha' : G.Holds (s*a^2) x') (hb' : G.Holds (s*b^2) y')
    (hc' : G.Holds (s*c^2) z') (hd' : G.Holds (s*d^2) w')
    (had : a≠d) (hbc : b≠c) :
    (a+c)*(b+d)*((x-z)*(y-w)*((x'-w')*(y'-z'))) =
      (a+d)*(b+c)*((x'-z')*(y'-w')*((x-w)*(y-z))) := by
  have h := Packing.cross hf ha hb hc hd
  have h' := Packing.cross hg ha' hb' hc' hd'
  have hq : (a^2-c^2)*(b^2-d^2)*((x'-w')*(y'-z')) =
      (x'-z')*(y'-w')*((a^2-d^2)*(b^2-c^2)) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hs)
    linear_combination h'
  apply mul_left_cancel₀ (mul_ne_zero (sub_ne_zero.mpr had) (sub_ne_zero.mpr hbc))
  linear_combination (x-w)*(y-z)*hq - (a+c)*(b+d)*((x'-w')*(y'-z'))*h

theorem ratio_red (h₂ : v 2=1) (hf : F.Proper) (hg : G.Proper) (hs : s≠0)
    (ha : F.Holds a x) (hb : F.Holds b y) (hc : F.Holds c z) (hd : F.Holds d w)
    (ha' : G.Holds (s*a^2) x') (hb' : G.Holds (s*b^2) y')
    (hc' : G.Holds (s*c^2) z') (hd' : G.Holds (s*d^2) w')
    (had : a≠d) (hbc : b≠c) (ua : v a=1) (ub : v b=1) (uc : v c=1) (ud : v d=1)
    (ux : v x=1) (uy : v y=1) (uz : v z=1) (uw : v w=1)
    (ux' : v x'=1) (uy' : v y'=1) (uz' : v z'=1) (uw' : v w'=1)
    (e₁ : v (a-b)<1) (e₂ : v (a-c)<1) (e₃ : v (a-d)<1) :
    Ratio (red v x) (red v y) (red v z) (red v w)
      (red v x') (red v y') (red v z') (red v w') := by
  let L {x : ℂ} (h : v x=1) : v.valuationSubring := ⟨x,h.le⟩
  have he : (L ua+L uc)*(L ub+L ud)*((L ux-L uz)*(L uy-L uw)*((L ux'-L uw')*(L uy'-L uz'))) =
      (L ua+L ud)*(L ub+L uc)*((L ux'-L uz')*(L uy'-L uw')*((L ux-L uw)*(L uy-L uz))) :=
    Subtype.ext (transfer hf hg hs ha hb hc hd ha' hb' hc' hd' had hbc)
  have hr := congrArg (residue v.valuationSubring) he
  have mapL {x : ℂ} (h : v x=1) : residue v.valuationSubring (L h)=red v x := (red_def h.le).symm
  simp only [map_mul,map_add,map_sub,mapL,←(red_eq ua.le ub.le).mpr e₁,
    ←(red_eq ua.le uc.le).mpr e₂,←(red_eq ua.le ud.le).mpr e₃] at hr
  have hn : red v a+red v a≠0 := by
    rw [←two_mul];exact mul_ne_zero (odd_char h₂) (red_unit ua)
  exact mul_left_cancel₀ (mul_ne_zero hn hn) hr

end Residue
end HalfFan

end Directions.BandGap.Lift

