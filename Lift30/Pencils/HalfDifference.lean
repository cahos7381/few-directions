/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Pencils.HalfExpand
public import Lift30.Torsion.FuTag

/-!
# Two cross ratios forbid four points of one sign under expansion
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace HalfFan
namespace Residue
open _root_.Directions.Torsion

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {v : Valuation ℂ Γ}
  {a b c d x y z w : ℂ} {F G : Form}

theorem double_cross (hf : F.Proper) (hg : G.Proper)
    (ha : F.Holds a x) (hb : F.Holds b y) (hc : F.Holds c z) (hd : F.Holds d w)
    (ha' : G.Holds (a^2) (x^2)) (hb' : G.Holds (b^2) (y^2))
    (hc' : G.Holds (c^2) (z^2)) (hd' : G.Holds (d^2) (w^2))
    (hac : a≠c) (hbd : b≠d) (hxw : x≠w) (hyz : y≠z) :
    (a-b)*(c-d)*((x+w)*(y+z))=(x-y)*(z-w)*((a+d)*(b+c)) := by
  have h := Fu.Packing.cross hf ha hb hc hd
  have h' := Fu.Packing.cross hg ha' hb' hc' hd'
  have hu : (a+c)*(b+d)*((x+w)*(y+z))=(x+z)*(y+w)*((a+d)*(b+c)) := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hac) (sub_ne_zero.mpr hbd))
      (mul_ne_zero (sub_ne_zero.mpr hxw) (sub_ne_zero.mpr hyz)))
    linear_combination h' - (x+z)*(y+w)*((a+d)*(b+c))*h
  linear_combination -hu

theorem unit_sum (h₂ : v 2=1) (ha : v a=1) (hs : v (a-b)<1) : v (a+b)=1 := by
  have he : v (2*a)=1 := by rw [map_mul,ha,h₂,mul_one]
  rw [show a+b=2*a-(a-b) by ring,v.map_sub_eq_of_lt_left (hs.trans_eq he.symm),he]

variable {ι : Type*} {T : Finset ι} {X Y : ι → ℂ} {h : ℕ}

theorem Expands.at_most_three (e : Expands v T X Y) (hv : v 2=1)
    (hh : 0<h) (f : Fu.Sample T X Y h F) (hg : G.Proper)
    (he : ∀ i∈T, G.Holds (X i^2) (Y i^2)) : T.card≤3 := by
  by_contra! hc
  obtain ⟨a,ha⟩ := card_pos.mp (show 0<T.card by omega)
  obtain ⟨b,hb,c,hc',d,hd,hbc,hbd,hcd⟩ := two_lt_card.mp
    (show 2<(T.erase a).card by rw [card_erase_of_mem ha];omega)
  obtain ⟨hba,hb⟩ := mem_erase.mp hb
  obtain ⟨hca,hc'⟩ := mem_erase.mp hc'
  obtain ⟨hda,hd⟩ := mem_erase.mp hd
  have hx (i) (hi : i∈T) := valroot v hh (f.hx i hi)
  have hy (i) (hi : i∈T) := valroot v hh (f.hy i hi)
  have h₁ := e.smaller ha hb (fun h => hba (f.hj hb ha h.symm))
  have h₂ := e.smaller hc' hd (fun h => hcd (f.hj hc' hd h))
  have ht := double_cross f.proper hg (f.holds _ ha) (f.holds _ hb)
    (f.holds _ hc') (f.holds _ hd) (he _ ha) (he _ hb) (he _ hc') (he _ hd)
    (fun h => hca (f.hi hc' ha h.symm)) (fun h => hbd (f.hi hb hd h))
    (fun h => hda (f.hj hd ha h.symm)) (fun h => hbc (f.hj hb hc' h))
  have hv' := congrArg v ht
  simp only [map_mul,unit_sum hv (hx _ ha) (e.close hy ha hd),
    unit_sum hv (hx _ hb) (e.close hy hb hc'),mul_one] at hv'
  have hu := v.map_add_le (hy a ha).le (hy d hd).le
  have hw := v.map_add_le (hy b hb).le (hy c hc').le
  have hl := (mul_le_mul' hu hw).trans_eq (one_mul _)
  have hp : 0<v (Y a-Y b) := zero_le.trans_lt h₁
  have he' := (mul_le_mul_of_nonneg_right h₁.le (zero_le :
    0≤v (X c-X d))).trans_lt (mul_lt_mul_of_pos_left h₂ hp)
  exact he'.not_ge (hv'.symm.trans_le ((mul_le_mul_of_nonneg_left hl zero_le).trans_eq (mul_one _)))

end Residue
end HalfFan

end Directions.BandGap.Lift

