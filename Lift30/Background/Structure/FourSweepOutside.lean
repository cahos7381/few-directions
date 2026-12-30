module

public import Lift30.Background.Results.JamisonBorderFull

/-!
# Complete cosets outside the unique incomplete layer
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


def outer (X H : Finset ℂˣ) (x : ℂˣ) := X \ translate x H

theorem Shell.outer_all (o : Shell A H X) (hx : x∈A) (hm : x*x∈missing A) :
    outer X H x⊆A := by
  intro y hy
  obtain ⟨hy,hh⟩ := mem_sdiff.mp hy
  exact (mem_union.mp ((o.union hx hm).symm.subset hy)).resolve_right hh

theorem Shell.outer_orbit (o : Shell A H X) (hy : y∈outer X H x) :
    translate y H⊆outer X H x := by
  obtain ⟨hy,hn⟩ := mem_sdiff.mp hy
  intro z hz
  refine mem_sdiff.mpr ⟨o.orbit hy hz,fun hh => hn ?_⟩
  rw [←power_eq o.group] at hh hz ⊢
  exact hz.symm.trans hh

theorem Shell.outer_product (o : Shell A H X) (hh : 2<H.card)
    (hx : x∈A) (hm : x*x∈missing A) (hz : z∈X) :
    translate z (outer X H x)⊆restricted A := by
  intro u hu
  obtain ⟨y,hy,rfl⟩ := mem_translate_iff.mp hu
  obtain ⟨a,ha,v,hv,h⟩ := mem_mul.mp (o.fill.subset hz)
  subst z
  have hb := o.outer_orbit hy (mem_translate hv)
  have hc := o.outer_all hx hm hb
  rw [mul_right_comm,mul_assoc]
  by_cases he : a=y*v
  · by_contra hn
    have h' : a*a∈missing A := mem_sdiff.mpr ⟨mul_mem_mul ha ha,by rw [he] at hn ⊢;exact hn⟩
    exact (mem_sdiff.mp hb).2 (he ▸ o.common hh hx hm ha h')
  exact mem_restricted.mpr ⟨_,ha,_,hc,he,rfl⟩

theorem Shell.enter (o : Shell A H X) (hx : x∈A) (hm : x*x∈missing A)
    (hu : (starts A d).card<H.card) (hy : y∈outer X H x) :
    y/d∈X := by
  by_contra hn
  have hs := o.starts_orbit (d:=d) (mem_filter.mpr ⟨(mem_sdiff.mp hy).1,hn⟩)
  have ht : translate y H⊆starts A d := by
    intro z hz
    exact mem_filter.mpr ⟨o.outer_all hx hm (o.outer_orbit hy hz),
      fun h => (mem_filter.mp (hs hz)).2 (o.contain h)⟩
  exact hu.not_ge ((card_translate ..).symm.le.trans (card_le_card ht))

theorem Shell.cyclic (o : Shell A H X) (hx : x∈A) (hm : x*x∈missing A)
    (hu : (starts A d).card<H.card) (hv : (starts A d⁻¹).card<H.card)
    (hy : y∈outer X H x) : y/d∈outer X H x := by
  have hs := o.enter hx hm hu hy
  refine mem_sdiff.mpr ⟨hs,?_⟩
  intro he
  have hd : d∈H := by
    apply o.symmetry
    intro z hz
    by_cases hh : z∈translate x H
    · rw [←o.group.coset_eq he] at hh
      obtain ⟨v,hv',rfl⟩ := mem_translate_iff.mp hh
      rw [←mul_assoc,mul_div_cancel]
      exact o.orbit (mem_sdiff.mp hy).1 (mem_translate hv')
    have hh' := o.enter hx hm hv (mem_sdiff.mpr ⟨hz,hh⟩)
    rwa [div_inv_eq_mul,mul_comm] at hh'
  apply (mem_sdiff.mp hy).2
  rw [←o.group.coset_eq he]
  exact mem_translate_iff.mpr ⟨d,hd,div_mul_cancel ..⟩

end Turn.Critical

end Directions
