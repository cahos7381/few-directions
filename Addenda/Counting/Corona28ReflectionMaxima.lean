module

public import Addenda.Counting.Corona28ReflectionFifth
public import Addenda.Counting.Corona28ReflectionLongCount

/-!
# Geometric second maxima and a reversal at nine phases
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate Pointwise Classical

namespace Directions.Corona

open Phase Turn Turn.Petals Turn.Shapes Turn.Rim Bands Bands.Critical

variable {P Q U V X Y C D T S A B : Finset ℂ} {h q k r n m e : ℕ} {a b c d g v z x y : ℂ}


theorem primitive_prime (hp : Nat.Prime k) : ((primitiveWords k).card : ℤ)=2^k-2 := by
  rw [←word_count hp.pos,hp.divisors,sum_insert (by simp [hp.ne_one.symm]),sum_singleton,
    ArithmeticFunction.moebius_apply_one,ArithmeticFunction.moebius_apply_prime hp,
    Nat.div_one,Nat.div_self hp.pos]
  ring

theorem primitive_two : (primitiveWords 2).card=2 := by
  have h := primitive_prime Nat.prime_two
  norm_num at h
  omega

theorem primitive_three : (primitiveWords 3).card=6 := by
  have h := primitive_prime Nat.prime_three
  norm_num at h
  omega

theorem strict_multiplicity (ht : UnitSet T) (hr : RigidChoice T) (hh : 0<h)
    (hk : 2*k=T.card+1) (hn : large n T.card) (hw : T.card*h+7≤2*n)
    (hs : ¬Punctured T k) (hl : n≤k*h) (hk' : 2≤k) (hm : 1<m)
    (hy : Reflected T → (catalogue T).card<4*m)
    (ha : ¬Reflected T → (catalogue T).card<2*m) :
    (Bands.fibre T h n).ncard<m*Bands.turns (k*h) h n := by
  have hp := turns_positive hh (by omega : 0<k) hl
  by_cases hc : (catalogue T).card<2*m
  · have hz := (Critical.upper ht hr hh hk hn hw hs).trans_lt (Nat.mul_lt_mul_of_pos_right hc hp)
    rw [mul_assoc] at hz
    omega
  have hy' := not_not.mp (mt ha hc)
  have hf := affine_many ht hr hh hk hn hw hs hk' (by omega)
  rw [ite_eq_left hy'] at hf
  have hz := hf.trans_lt (Nat.mul_lt_mul_of_pos_right (hy hy') hp)
  rw [mul_assoc] at hz
  omega

/-- At k=9 the asymmetric support with six roots beats the symmetric support
with eight. The effect is visible even without any deleted vertices. -/
theorem nine_affine (ht : UnitSet T) (hr : RigidChoice T) (hh : 0<h)
    (hk : 2*9=T.card+1) (hn : large n T.card) (hw : T.card*h+7≤2*n)
    (hs : ¬Punctured T 9) (hl : n≤9*h) :
    (Bands.fibre T h n).ncard≤3*Bands.turns (9*h) h n ∧
    ((Bands.fibre T h n).ncard=3*Bands.turns (9*h) h n ↔ TripleForm T 3) := by
  by_cases w : TripleForm T 3
  · have h := w.affine (by decide) hh hn hw
    rw [primitive_three,show 3*3=9 by decide] at h
    exact ⟨by omega,fun _ => w,fun _ => by omega⟩
  have hy : Reflected T → (catalogue T).card<4*3 :=
    fun _ => (nine_best ht hr hk hs).1.trans_lt (by decide)
  have ha : ¬Reflected T → (catalogue T).card<2*3 := by
    intro ha
    rcases asymmetric_fifth ht hr hk (by decide) ha with ⟨_,w'⟩|h
    · exact (w w').elim
    exact h.trans_lt (by decide)
  have h := strict_multiplicity ht hr hh hk hn hw hs hl (by decide) (by decide) hy ha
  exact ⟨h.le,iff_of_false h.ne w⟩

theorem third_affine_exact (ht : UnitSet T) (hr : RigidChoice T) (hh : 0<h)
    (hk : 2*(3*e)=T.card+1) (hn : large n T.card) (hw : T.card*h+7≤2*n)
    (hs : ¬Punctured T (3*e)) (he : 3≤e) (hl : n≤3*e*h) :
    (Bands.fibre T h n).ncard*2≤(primitiveWords e).card*Bands.turns (3*e*h) h n ∧
    ((Bands.fibre T h n).ncard*2=(primitiveWords e).card*Bands.turns (3*e*h) h n ↔
      TripleForm T e) := by
  by_cases hl' : 4≤e
  · exact third_affine ht hr hh hk hn hw hs hl' hl
  have : e=3 := by omega
  subst e
  rw [primitive_three,show 3*3=9 by decide]
  obtain ⟨hu,he⟩ := nine_affine ht hr hh hk hn hw hs hl
  rw [←he]
  omega

theorem fringe_affine_exact (ht : UnitSet T) (hr : RigidChoice T) (hh : 0<h)
    (hk : 2*k=T.card+1) (hn : large n T.card) (hw : T.card*h+7≤2*n)
    (hs : ¬Punctured T k) (hl : n≤k*h) (he : k=r*q+1) (hp : 2≤r)
    (hq : q=3 ∨ (q=4 ∧ k%3=2)) :
    (Bands.fibre T h n).ncard≤2^(r-1)*Bands.turns (k*h) h n ∧
    ((Bands.fibre T h n).ncard=2^(r-1)*Bands.turns (k*h) h n ↔
      RotatedFringe T q r) := by
  have hv : k=3*r+1 ∧ q=3 ∨ k=4*r+1 ∧ q=4 ∧ k%3=2 := by
    rcases hq with h|⟨h,g⟩
    · subst q;left;omega
    subst q;right;omega
  by_cases w : RotatedFringe T q r
  · have h := w.affine (by omega) (by omega) hh hn hw
    rw [←he] at h
    exact ⟨h.le,iff_of_true h w⟩
  have hy : Reflected T → (catalogue T).card<4*2^(r-1) := by
    intro _
    rw [show 4*2^(r-1)=2^(r+1) by
      rw [show 4=(2:ℕ)^2 by decide,←pow_add,show 2+(r-1)=r+1 by omega]]
    rcases hv with ⟨hk',hq'⟩|⟨hk',hq',hm⟩
    · subst q;subst k
      obtain ⟨h₁,h₂⟩ := third_one_best ht hr hk hs (by omega)
      exact lt_of_le_of_ne h₁ (fun h => w (h₂.mp h))
    subst q
    obtain ⟨h₁,h₂⟩ := quarter_best ht hr hk hs hm (by omega)
    rw [show k/4=r by omega] at h₁ h₂
    exact lt_of_le_of_ne h₁ (fun h => w (h₂.mp h))
  have ha : ¬Reflected T → (catalogue T).card<2*2^(r-1) := by
    intro ha
    rw [←pow_succ',Nat.sub_add_cancel (by omega : 1≤r)]
    rcases asymmetric_fifth ht hr hk (by omega) ha with ⟨h,-⟩|h
    · omega
    exact h.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  have hm : 1<2^(r-1) := one_lt_pow₀ (by decide) (by omega)
  have h := strict_multiplicity ht hr hh hk hn hw hs hl (by omega) hm hy ha
  exact ⟨h.le,iff_of_false h.ne w⟩

end Directions.Corona
