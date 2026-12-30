/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Torsion.FuSixHigh
public import Frontier.Torsion.FuSixEnergy

/-!
# Two nonzero Fourier terms force a monomial phase
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace Fu
namespace Six
open _root_.Directions.Torsion IntermediateField
open scoped ComplexConjugate

variable {m p n : ℕ} {r a b : ℂ} {ι : Type*} {T : Finset ι} {X : ι → ℂ}

theorem pair_cancel (ha : ‖a‖=1) (hb : ‖b‖=1) (hr : ‖r‖=1)
    (he : (a+b)*conj (a+b)=(1-r)*conj (1-r)) :
    a = -r*b ∨ b = -r*a := by
  rw [map_add,complementary hr] at he
  have hh : a*conj b+b*conj a+r+conj r=0 := by
    linear_combination he - unit_conj ha - unit_conj hb
  have h : (a+r*b)*(b+r*a)=0 := by
    linear_combination r*a*b*hh - r*a^2*unit_conj hb - r*b^2*unit_conj ha -
      a*b*unit_conj hr
  rw [mul_eq_zero,←eq_neg_iff_add_eq_zero,←eq_neg_iff_add_eq_zero] at h
  simpa only [neg_mul] using h

namespace Bad
variable (d : Bad T X m r)
include d

theorem not_two : (∑ i∈T,X i)*conj (∑ i∈T,X i) ≠ 2 := by
  rw [d.eq,complementary (root_unit d.pos d.phase)]
  intro h
  have hh : r = -conj r := by linear_combination -h
  have he := d.phase
  have h₁ := d.odd
  rw [hh,h₁.neg_pow,←map_pow,d.phase,map_one] at he
  norm_num at he

theorem no_pair (hs : ∑ i∈T,X i=a+b) (ha : a∈cyc m) (hb : b∈cyc m)
    (ia : IsIntegral ℤ a) (ib : IsIntegral ℤ b) (na : a≠0) (nb : b≠0)
    (he : a*conj a+b*conj b=2) : False := by
  obtain ⟨ha',hb'⟩ := two_norm d.pos ha hb ia ib na nb he
  have hh := d.eq
  rw [hs] at hh
  apply d.bad
  rw [hs]
  have hn := sub_ne_zero.mpr d.ne.symm
  rcases pair_cancel ha' hb' (root_unit d.pos d.phase) hh with h|h
  · rw [show (a+b)/(1-r)=b by rw [div_eq_iff hn,h];ring]
    exact unit_order d.pos hb ib hb'
  rw [show (a+b)/(1-r)=a by rw [div_eq_iff hn,h];ring]
  exact unit_order d.pos ha ia ha'

theorem no_energy {J : Type*} {U : Finset J} {f : J → ℂ}
    (hs : ∑ j∈U,f j=∑ i∈T,X i)
    (hu : ∀ j∈U,f j∈cyc m) (hi : ∀ j∈U,IsIntegral ℤ (f j))
    (he : ∑ j∈U,f j*conj (f j)=2) : False := by
  let A := U.filter fun j => f j≠0
  have hs' : ∑ j∈A,f j=∑ i∈T,X i := (sum_filter_ne_zero (f:=f) U).trans hs
  have he' : ∑ j∈A,f j*conj (f j)=2 :=
    (sum_filter_of_ne (s:=U) (f:=fun i => f i*conj (f i)) (p:=fun i => f i≠0)
      (fun i _ hn hx => hn (by rw [hx,zero_mul]))).trans he
  have hc : A.card≤2 := two_count d.pos hu hi he
  rcases show A.card=0 ∨ A.card=1 ∨ A.card=2 by omega with h|h|h
  · rw [card_eq_zero.mp h,sum_empty] at he'
    norm_num at he'
  · obtain ⟨j,hj⟩ := card_eq_one.mp h
    rw [hj,sum_singleton] at hs' he'
    exact d.not_two (by rw [←hs',he'])
  obtain ⟨i,j,hij,h⟩ := card_eq_two.mp h
  have hii : i∈A := by rw [h];simp
  have hjj : j∈A := by rw [h];simp
  obtain ⟨hi',hini⟩ := mem_filter.mp hii
  obtain ⟨hj',hinj⟩ := mem_filter.mp hjj
  rw [h,sum_insert (by simpa using hij),sum_singleton] at hs' he'
  exact d.no_pair hs'.symm (hu i hi') (hu j hj') (hi i hi') (hi j hj') hini hinj he'

end Bad

theorem Bad.no_high (b : Bad T X (p*n) r) (hp : p.Prime) (hn : 0<n) (hd : p∣n)
    (hr : IsPrimitiveRoot (r^n) p) : False := by
  obtain ⟨d⟩ := group_exists hp.pos hn hr b.roots
  exact b.no_energy d.sum_terms
    (fun j _ => within b.pos fun i hi => b.roots i (d.sub j hi))
    (fun j _ => integral b.pos fun i hi => b.roots i (d.sub j hi))
    (b.high hp hn hd hr d)

end Six
end Fu

end Directions.BandGap.Lift
