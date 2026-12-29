module

public import Directions.Arithmetic.CoronaReflect

/-!
# The ratio of the two missing labels has odd order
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
    {A B C X Y H U W T : Finset ℂˣ} {x y z p q a b c d w v t u : ℂˣ}
    {g α β : ℂ} {i j k l h n m N r : ℕ}


namespace Shell
variable (s : Shell A H X)
include s

theorem propagate (hx : x∈A) (hm : x*x∈missing A) (hz : z∈H)
    (hn : x*x*z∈missing A) (hu : u∈fibre A H x) (hd : u*u≠x*x*z) :
    u/z∈fibre A H x := by
  have hv : x*x*z/u∈translate x H := by
    obtain ⟨v,hv,he⟩ := mem_translate_iff.mp (reflected_layer s.group (mem_inter.mp hu).2)
    exact mem_translate_iff.mpr ⟨_,s.group.mul_mem hv hz,
      by rw [←mul_assoc,he,div_mul_eq_mul_div]⟩
  have hw : x*x*z/u∉A := by
    intro hw
    have he : (x*x*z/u)*u=x*x*z := div_mul_cancel ..
    have hh := eq_of_missing hw (mem_inter.mp hu).1 (he.symm ▸ hn)
    exact hd (by rwa [hh] at he)
  refine mem_inter.mpr ⟨?_,?_⟩
  · have hh := s.reflect hx hm hv hw
    rwa [div_div_eq_mul_div,mul_div_mul_left_eq_div] at hh
  obtain ⟨v,ht,rfl⟩ := mem_translate_iff.mp (mem_inter.mp hu).2
  exact mem_translate_iff.mpr ⟨_,s.group.div_mem ht hz,(mul_div_assoc ..).symm⟩

theorem odd_ratio (hx : x∈A) (hm : x*x∈missing A) (hz : z∈H)
    (hn : x*x*z∈missing A) (hd : z≠1) : Odd (orderOf z) := by
  by_contra he
  have walk (i : ℕ) : x/z^i∈fibre A H x := by
    induction i with
    | zero =>
      rw [pow_zero,div_one]
      exact mem_inter.mpr ⟨hx,self_mem_translate s.group.one_mem⟩
    | succ i ih =>
      rw [pow_succ,←div_div]
      apply s.propagate hx hm hz hn ih
      intro ht
      rw [div_mul_div_comm,div_eq_iff_eq_mul] at ht
      have h1 : z^(2*i+1)=1 := by
        rw [pow_succ',pow_mul',sq]
        exact mul_left_cancel (a:=x*x) (by rw [mul_one,←mul_assoc];exact ht.symm)
      exact he (Odd.of_dvd_nat (show Odd (2*i+1) from ⟨i,by omega⟩)
        (orderOf_dvd_of_pow_eq_one h1))
  have h1 := period_pow s.group hz
  rw [show H.card=H.card-1+1 by have := s.positive;omega,pow_succ] at h1
  have hp := (mem_inter.mp (walk (H.card-1))).1
  rw [eq_inv_of_mul_eq_one_left h1,div_inv_eq_mul] at hp
  have hq := eq_of_missing hx hp (by rwa [←mul_assoc])
  exact hd (mul_left_cancel (show x*z=x*1 by rwa [mul_one,eq_comm]))

end Shell

namespace Shell
variable (s : Shell A H X)
include s

theorem exceptional_ratio (hh : 2<H.card) (ha : a∈missing A) (hb : b∈missing A)
    (hd : a≠b) : b/a∈H ∧ Odd (orderOf (b/a)) ∧ 1<orderOf (b/a) ∧ orderOf (b/a)∣H.card := by
  obtain ⟨x,hx,rfl⟩ := exists_square_of_missing ha
  obtain ⟨y,hy,rfl⟩ := exists_square_of_missing hb
  have hz := s.quotient_mem hh hx ha hy hb
  have hne : y*y/(x*x)≠1 := fun h => hd (div_eq_one.mp h).symm
  have hu := s.odd_ratio hx ha hz (by rwa [mul_div_cancel]) hne
  have hn := mt orderOf_eq_one_iff.mp hne
  have hp := Nat.odd_iff.mp hu
  exact ⟨hz,hu,by omega,orderOf_dvd_of_pow_eq_one (period_pow s.group hz)⟩

theorem odd_factor (hh : 2<H.card) : ∃ d, 1<d ∧ Odd d ∧ d∣H.card := by
  obtain ⟨a,b,hd,he⟩ := card_eq_two.mp s.two
  obtain ⟨-,ho,hl,hv⟩ := s.exceptional_ratio hh (a:=a) (b:=b)
    (by simp [he]) (by simp [he]) hd
  exact ⟨_,hl,ho,hv⟩

end Shell

end Turn.Critical

end Directions
