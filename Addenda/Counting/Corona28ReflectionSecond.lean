module

public import Addenda.Counting.Corona28ReflectionSmall

/-!
# A closed geometric second-maximum table on nine residue classes
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate Pointwise Classical

namespace Directions.Corona

open Phase Turn Turn.Petals Turn.Shapes Turn.Rim Bands Bands.Critical

variable {P Q U V X Y C D T S A B : Finset ℂ} {h q k r n m e : ℕ} {a b c d g v z x y : ℂ}


/-- Twice the geometric runner-up multiplicity per rotation orbit count.
Only asserted for SecondIndex k. -/
def secondFactor (k : ℕ) :=
  if k≤6 then 2
  else if k%3=0 then primitiveCount (k/3)
  else if k%3=1 then 2^(k/3) else 2^(k/4)

def affineSecondModel (T : Finset ℂ) (k h n : ℕ) :=
  if k≤6 then
    (catalogue T).card=4 ∨ ((catalogue T).card=2 ∧ (¬Reflected T ∨ n=k*h))
  else if k%3=0 then TripleForm T (k/3)
  else if k%3=1 then RotatedFringe T 3 (k/3)
  else RotatedFringe T 4 (k/4)

theorem affine_second (ht : UnitSet T) (hr : RigidChoice T) (hh : 0<h)
    (hk : 2*k=T.card+1) (hn : large n T.card) (hw : T.card*h+7≤2*n)
    (hs : ¬Punctured T k) (hl : n≤k*h) (hi : SecondIndex k) :
    (Bands.fibre T h n).ncard*2≤secondFactor k*Bands.turns (k*h) h n ∧
    ((Bands.fibre T h n).ncard*2=secondFactor k*Bands.turns (k*h) h n ↔
      affineSecondModel T k h n) := by
  obtain ⟨hk',hi⟩ := hi
  unfold secondFactor affineSecondModel
  by_cases hu : k≤6
  · rw [ite_eq_left hu,ite_eq_left hu]
    obtain ⟨h₁,h₂⟩ := small_affine ht hr hh hk hn hw hs hl hk' hu
    rw [←h₂]
    omega
  rw [ite_eq_right hu,ite_eq_right hu]
  by_cases hmod : k%3=0
  · rw [ite_eq_left hmod,ite_eq_left hmod,primitive_eq (by omega)]
    have he : 3*(k/3)=k := by omega
    have hf := third_affine_exact ht hr hh (e:=k/3) (by rwa [he]) hn hw
      (by rwa [he]) (by omega) (by rwa [he])
    rwa [he] at hf
  rw [ite_eq_right hmod,ite_eq_right hmod]
  have haux (q r : ℕ) (he : k=r*q+1) (hp : 2≤r)
      (hq : q=3 ∨ (q=4 ∧ k%3=2)) :
      (Bands.fibre T h n).ncard*2≤2^r*Bands.turns (k*h) h n ∧
      ((Bands.fibre T h n).ncard*2=2^r*Bands.turns (k*h) h n ↔ RotatedFringe T q r) := by
    obtain ⟨h₁,h₂⟩ := fringe_affine_exact ht hr hh hk hn hw hs hl he hp hq
    have hm : (2:ℕ)^r=2^(r-1)*2 := by rw [←pow_succ,Nat.sub_add_cancel (by omega)]
    rw [←h₂,hm,mul_right_comm _ 2]
    omega
  by_cases hv : k%3=1
  · rw [ite_eq_left hv,ite_eq_left hv]
    exact haux 3 (k/3) (by omega) (by omega) (.inl rfl)
  rw [ite_eq_right hv,ite_eq_right hv]
  exact haux 4 (k/4) (by omega) (by omega) (.inr ⟨rfl,by omega⟩)

theorem affine_second_model (hi : SecondIndex k) (h n : ℕ) :
    ∃ T:Finset ℂ, UnitSet T ∧ RigidChoice T ∧ 2*k=T.card+1 ∧ ¬Punctured T k ∧
      affineSecondModel T k h n := by
  obtain ⟨hk',hi⟩ := hi
  by_cases hu : k≤6
  · by_cases hm : k=3
    · subst k
      obtain ⟨v,hv,ha⟩ := generator
      have hd : Distinct v 4 := fun _ h _ => ha _ h
      obtain ⟨ht,hr,hs,hk,hc⟩ := triple_exact (by decide : 0<1) hv hd
      refine ⟨_,ht,hr,hk.symm,hs,?_⟩
      rw [affineSecondModel,ite_eq_left hu]
      exact .inr ⟨hc.trans Critical.word_one,.inl (triple_asymmetric (by decide) hv hd)⟩
    obtain ⟨ht,hr,hs,hk,hc⟩ := fringe_exact (by omega : 3≤k-1) (by decide : 0<1)
    rw [show 1*(k-1)+1=k by omega] at hk hs
    refine ⟨_,ht,hr,hk.symm,hs,?_⟩
    rw [affineSecondModel,ite_eq_left hu]
    exact .inl hc
  by_cases hm : k%3=0
  · obtain ⟨v,hv,ha⟩ := generator
    have hd : Distinct v 4 := fun _ h _ => ha _ h
    obtain ⟨ht,hr,hs,hk,_⟩ := triple_exact (by omega : 0<k/3) hv hd
    rw [show 3*(k/3)=k by omega] at hk hs
    refine ⟨_,ht,hr,hk.symm,hs,?_⟩
    rw [affineSecondModel,ite_eq_right hu,ite_eq_left hm]
    exact ⟨1,v,norm_one,hv,hd,(shift_one _).symm⟩
  by_cases hp : k%3=1
  · obtain ⟨ht,hr,hs,hk,_⟩ := fringe_exact (by decide : 3≤3) (by omega : 0<k/3)
    rw [show k/3*3+1=k by omega] at hk hs
    refine ⟨_,ht,hr,hk.symm,hs,?_⟩
    rw [affineSecondModel,ite_eq_right hu,ite_eq_right hm,ite_eq_left hp]
    exact ⟨1,norm_one,(shift_one _).symm⟩
  obtain ⟨ht,hr,hs,hk,_⟩ := fringe_exact (by decide : 3≤4) (by omega : 0<k/4)
  rw [show k/4*4+1=k by omega] at hk hs
  refine ⟨_,ht,hr,hk.symm,hs,?_⟩
  rw [affineSecondModel,ite_eq_right hu,ite_eq_right hm,ite_eq_right hp]
  exact ⟨1,norm_one,(shift_one _).symm⟩

theorem affine_second_attained (hh : 0<h)
    (hn : large n (2*k-1)) (hw : (2*k-1)*h+7≤2*n)
    (hl : n≤k*h) (hi : SecondIndex k) :
    ∃ T:Finset ℂ, UnitSet T ∧ RigidChoice T ∧ 2*k=T.card+1 ∧ ¬Punctured T k ∧
      (Bands.fibre T h n).ncard*2=secondFactor k*Bands.turns (k*h) h n := by
  obtain ⟨T,ht,hr,hk,hs,hmodel⟩ := affine_second_model hi h n
  rw [show 2*k-1=T.card by omega] at hn hw
  exact ⟨T,ht,hr,hk,hs,(affine_second ht hr hh hk hn hw hs hl hi).2.mpr hmodel⟩

end Directions.Corona
