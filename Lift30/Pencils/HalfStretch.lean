/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Pencils.HalfLocal
public import Lift30.Pencils.HalfSix

/-!
# Strict local expansion on a chord family outside exact balance
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace HalfFan
namespace Residue
open _root_.Directions.Chord

open scoped ComplexConjugate
variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {v : Valuation ℂ Γ}
  {h : ℕ} {p a b x y : ℂ}

namespace Row
variable (d : Row h p a b)
include d

theorem chord_difference (hx : x∈band h p a b) (hy : y∈band h p a b)
    (v : Valuation ℂ Γ) :
    v (x/a-y/a)*(v a*v (1-conj p*partner p y)) =
      v (partner p x/b-partner p y/b)*(v b*v (1-conj p*x)) := by
  have ht : (x-y)*(1-conj p*partner p y)=(partner p y-partner p x)*(1-conj p*x) := by
    linear_combination d.equation hy - d.equation hx
  have he := congrArg v ht
  rw [map_mul,map_mul,v.map_sub_swap (partner p y) (partner p x)] at he
  rw [←sub_div,←sub_div,map_div₀,map_div₀,←mul_assoc,←mul_assoc,
    div_mul_cancel₀ _ (by simpa using unit_ne d.left : v a≠0),
    div_mul_cancel₀ _ (by simpa using unit_ne d.right : v b≠0)]
  exact he

theorem den_right (hx : x∈band h p a b) : 1-conj p*x≠0 := by
  intro he
  have h : p=x := by
    linear_combination d.equation hx + partner p x*he
  exact d.off (h.symm ▸ d.first hx)

theorem inflates (v : Valuation ℂ Γ) (hab : v a<v b) (hu : v p<v b) :
    Expands v (band h p a b) (fun x => x/a) (fun x => partner p x/b) := by
  intro x hx
  have hs := d.sizes v hx
  have ht : v (1-conj p*x)<1 := by
    have he : v ((1-conj p*x)*partner p x)<v b := by
      rw [show (1-conj p*x)*partner p x=p-x by linear_combination -d.equation hx]
      exact v.map_sub_lt hu (hs.1.trans_lt hab)
    rw [map_mul,hs.2] at he
    exact lt_of_mul_lt_mul_right (he.trans_eq (one_mul _).symm) zero_le
  refine ⟨_,pos_iff_ne_zero.mpr (by simpa using d.den_right hx),ht,?_⟩
  intro y hy
  have hq : v (conj p)*v a=1 := by
    have he := v.map_eq_of_sub_lt (show v (conj p*x-1)<v 1 by rw [map_one,v.map_sub_swap];exact ht)
    rwa [map_mul,hs.1,map_one] at he
  have hd : 1<v (conj p)*v b := hq.symm.trans_lt
    (mul_lt_mul_of_pos_left hab (pos_iff_ne_zero.mpr (by simpa using d.nz)))
  have he := d.chord_difference hx hy v
  rw [v.map_sub_eq_of_lt_right (show v 1<v (conj p*partner p y) by rw [map_one,map_mul,(d.sizes v hy).2];exact hd),
    map_mul,(d.sizes v hy).2,←mul_assoc (v a),mul_comm (v a) _,hq,one_mul] at he
  apply mul_right_cancel₀ (show v b≠0 by simpa using unit_ne d.right)
  rw [he]
  ac_rfl

theorem deflates (v : Valuation ℂ Γ) (hab : v a<v b) (hu : v (conj p)*v a*v b<v b) :
    Expands v (band h p a b) (fun x => partner p x/b) (fun x => x/a) := by
  have hb : 0<v b := pos_iff_ne_zero.mpr (by simpa using unit_ne d.right)
  have ha : v (conj p)*v a<1 := lt_of_mul_lt_mul_right (hu.trans_eq (one_mul _).symm) zero_le
  intro y hy
  have h' : partner p y∈band h p b a := by
    rw [band,mem_filter,(through_partner (d.first hy) d.off).swap.partner_eq (d.last hy) d.off]
    exact ⟨(mem_filter.mp hy).2,(mem_filter.mp hy).1⟩
  have ht : v a*v (1-conj p*partner p y)<v b := by
    rw [←map_mul,mul_sub,mul_one]
    exact v.map_sub_lt hab (by rwa [map_mul,map_mul,(d.sizes v hy).2,←mul_assoc,mul_comm (v a)])
  refine ⟨v a*v (1-conj p*partner p y)/v b,
    div_pos (mul_pos (pos_iff_ne_zero.mpr (by simpa using unit_ne d.left))
      (pos_iff_ne_zero.mpr (by simpa using d.rev.den_right h'))) hb,(div_lt_one₀ hb).mpr ht,?_⟩
  intro x hx
  have he := d.chord_difference hx hy v
  rw [v.map_one_sub_of_lt (show v (conj p*x)<1 by rw [map_mul,(d.sizes v hx).1];exact ha),mul_one] at he
  rw [v.map_sub_swap (partner p y/b),v.map_sub_swap (y/a),div_mul_eq_mul_div,mul_comm (_*_) _,
    he,mul_div_cancel_right₀ _ hb.ne']

theorem six (v : Valuation ℂ Γ) (hab : v a<v b) (hn : 6<(band h p a b).card) :
    v b≤v p ∧ v p=v (conj p)*v a*v b := by
  have hp : v b≤v p := by
    by_contra! he
    exact hn.not_ge ((d.inflates v hab he).six d.pos d.chart)
  have hq : v b≤v (conj p)*v a*v b := by
    by_contra! he
    have f := d.chart
    exact hn.not_ge ((d.deflates v hab he).six d.pos
      (F:=Fu.swap ((Fu.ray p (conj p)).scale a b))
      ⟨f.hj,f.hi,f.hy,f.hx,Fu.swap_proper f.proper,Fu.swap_mixed f.mixed,
        fun _ hx => Fu.swap_iff.mpr (f.holds _ hx)⟩)
  refine ⟨hp,?_⟩
  rcases d.balance v hab.le (by omega) with h|h
  · exact (h.1.trans hq).antisymm (h.2.trans hp)
  exact h

theorem budget (v : Valuation ℂ Γ) (hab : v a<v b) :
    Budget (band h p a b).card (v b) (v p) (v (conj p)*v a*v b) := by
  have hb := d.balance v hab.le
  have ha : 0 < (band h p a b).card → v b≤v p ∨ v b≤v (conj p)*v a*v b := by
    intro hn
    obtain ⟨x,hx⟩ := card_pos.mp hn
    have hs := d.sizes v hx
    have he := v.map_add (p) (conj p*x*partner p x)
    rw [d.equation hx,v.map_add_eq_of_lt_right (by rwa [hs.1,hs.2]),
      map_mul,map_mul,hs.1,hs.2,le_max_iff] at he
    exact he
  exact ⟨hb,ha,d.six v hab⟩

end Row
end Residue
end HalfFan

end Directions.BandGap.Lift

