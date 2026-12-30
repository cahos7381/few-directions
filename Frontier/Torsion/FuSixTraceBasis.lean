/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Torsion.FuSixEleven

/-!
# The real trace bases in orders five and seven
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

variable {n : ℕ} {r A B C : ℂ}

theorem unique_five (hn : 0<n) (hc : Nat.Coprime 5 n) (hr : IsPrimitiveRoot r 5)
    (ha : A∈cyc n) (hb : B∈cyc n) (he : A+B*(r+r^4)=0) : A=0 ∧ B=0 := by
  let u := fun j : ℕ => if j=0 then A else if j=1 ∨ j=4 then B else 0
  have hf (j) (_ : j<5) : u j∈cyc n := by
    unfold u
    split_ifs <;> first | exact ha | exact hb | exact (cyc n).zero_mem
  have hs : ∑ j∈range 5,r^j*u j=0 := by
    norm_num [sum_range_succ,u]
    linear_combination he
  exact ⟨unique_relation Nat.prime_five hn hc hr hf hs (i:=0) (j:=2) (by decide) (by decide),
    unique_relation Nat.prime_five hn hc hr hf hs (i:=1) (j:=2) (by decide) (by decide)⟩

theorem unique_seven (hn : 0<n) (hc : Nat.Coprime 7 n) (hr : IsPrimitiveRoot r 7)
    (ha : A∈cyc n) (hb : B∈cyc n) (hc' : C∈cyc n)
    (he : A+B*(r+r^6)+C*(r^2+r^5)=0) : A=0 ∧ B=0 ∧ C=0 := by
  let u := fun j : ℕ => if j=0 then A else if j=1 ∨ j=6 then B else if j=2 ∨ j=5 then C else 0
  have hf (j) (_ : j<7) : u j∈cyc n := by
    unfold u
    split_ifs <;> first | exact ha | exact hb | exact hc' | exact (cyc n).zero_mem
  have hs : ∑ j∈range 7,r^j*u j=0 := by
    norm_num [sum_range_succ,u]
    linear_combination he
  exact ⟨unique_relation (by decide) hn hc hr hf hs (i:=0) (j:=3) (by decide) (by decide),
    unique_relation (by decide) hn hc hr hf hs (i:=1) (j:=3) (by decide) (by decide),
    unique_relation (by decide) hn hc hr hf hs (i:=2) (j:=3) (by decide) (by decide)⟩

theorem no_perpendicular (hn : Odd n) (ha : A^(2*n)=1) (hb : B^(2*n)=1)
    (hA : ‖A‖=1) (hB : ‖B‖=1) (he : A*conj B+B*conj A=0) : False := by
  have ht : A^2=-(B^2) := by
    linear_combination A*B*he - A^2*unit_conj hB - B^2*unit_conj hA
  rw [pow_mul,ht,hn.neg_pow,←pow_mul,hb] at ha
  norm_num at ha

theorem conjugate (hn : 0<n) (ha : A∈cyc n) : conj A∈cyc n := map_cyc hn ha starRingAut

theorem ci (ha : IsIntegral ℤ A) : IsIntegral ℤ (conj A) := by
  exact IsIntegral.map_of_comp_eq (RingHom.id ℤ) (conj : ℂ →+* ℂ) (by ext;simp) ha

theorem no_two (hn : Odd n) (hm : 0<n) (ha : A∈cyc n) (hb : B∈cyc n)
    (ia : IsIntegral ℤ A) (ib : IsIntegral ℤ B)
    (he : A*conj A+B*conj B=2)
    (hd : A*conj B+B*conj A-B*conj B= -1) : False := by
  have na : A≠0 := by intro h;rw [h,map_zero] at he hd;apply (one_ne_zero : (1:ℂ)≠0);linear_combination -he-hd
  have nb : B≠0 := by intro h;rw [h,map_zero] at hd;apply (one_ne_zero : (1:ℂ)≠0);linear_combination hd
  obtain ⟨ha',hb'⟩ := two_norm hm ha hb ia ib na nb he
  apply no_perpendicular hn (unit_order hm ha ia ha') (unit_order hm hb ib hb') ha' hb'
  linear_combination hd + unit_conj hb'

end Six
end Fu

end Directions.BandGap.Lift
