module

public import Addenda.Counting.Corona28ReflectionTypes

/-!
# Affine multiplicities of the runner-up models
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate Pointwise Classical

namespace Directions.Corona

open Phase Turn Turn.Petals Turn.Shapes Turn.Rim Bands Bands.Critical

variable {P Q U V X Y C D T S A B : Finset ℂ} {h q k r n m e : ℕ} {a b c d g v z x y : ℂ}


theorem TripleForm.affine (w : TripleForm T e) (he : 0<e) (hh : 0<h)
    (hn : large n T.card) (hw : T.card*h+7≤2*n) :
    (Bands.fibre T h n).ncard*2=(primitiveWords e).card*Bands.turns (3*e*h) h n := by
  obtain ⟨ht,hr,hs,hk⟩ := w.valid he
  rw [←w.value he]
  exact affine_pairs ht hr hh hk.symm hn hw hs (w.asymmetric he)

theorem RotatedFringe.affine (w : RotatedFringe T q r) (hq : 3≤q) (hr : 0<r) (hh : 0<h)
    (hn : large n T.card) (hw : T.card*h+7≤2*n) :
    (Bands.fibre T h n).ncard=2^(r-1)*Bands.turns ((r*q+1)*h) h n := by
  obtain ⟨a,ha,rfl⟩ := w
  rw [shift_size (unit_ne ha)] at hn hw
  rw [fibre_rotate hh ha]
  obtain ⟨ht,ht',hs,hk,hc⟩ := fringe_exact hq hr
  have hd : 2<(catalogue (fringe q r)).card := by
    rw [hc]
    exact Nat.pow_lt_pow_right (by decide : 1<2) (by omega : 1<r+1)
  have he := affine_many ht ht' hh hk.symm hn hw hs (by nlinarith) hd
  have hp : 2^(r+1)=2^(r-1)*4 := by
    calc
      _ = 2^(r-1+2) := by rw [show r-1+2=r+1 by omega]
      _ = _ := pow_add _ _ _
  rw [ite_eq_left (fringe_symmetric (by omega : 0<q) r),hc,hp,mul_right_comm _ 4] at he
  exact Nat.mul_right_cancel (by decide : 0<4) he

theorem third_affine (ht : UnitSet T) (hr : RigidChoice T) (hh : 0<h)
    (hk : 2*(3*e)=T.card+1) (hn : large n T.card) (hw : T.card*h+7≤2*n)
    (hs : ¬Punctured T (3*e)) (he : 4≤e) (hl : n≤3*e*h) :
    (Bands.fibre T h n).ncard*2≤(primitiveWords e).card*Bands.turns (3*e*h) h n ∧
    ((Bands.fibre T h n).ncard*2=(primitiveWords e).card*Bands.turns (3*e*h) h n ↔
      TripleForm T e) := by
  obtain ⟨hc,heq⟩ := third_best ht hr hk hs he
  have hu := Critical.upper ht hr hh hk hn hw hs
  refine ⟨hu.trans (Nat.mul_le_mul_right _ hc),fun hf => ?_,fun w => w.affine (by omega) hh hn hw⟩
  rw [hf] at hu
  exact heq.mp (le_antisymm hc (Nat.le_of_mul_le_mul_right hu
    (turns_positive hh (by omega) hl)))

theorem third_one_affine_upper (ht : UnitSet T) (hr : RigidChoice T) (hh : 0<h)
    (hk : 2*(3*e+1)=T.card+1) (hn : large n T.card) (hw : T.card*h+7≤2*n)
    (hs : ¬Punctured T (3*e+1)) (he : 0<e) :
    (Bands.fibre T h n).ncard≤2^(e-1)*Bands.turns ((3*e+1)*h) h n := by
  rcases third_one_gap ht hr hk hs he with ⟨r,hp,hk',w⟩|hc
  · have hex : r=e := by omega
    subst r
    rw [mul_comm 3 e]
    exact (RotatedFringe.affine w (by decide) he hh hn hw).le
  have hu := (Critical.upper ht hr hh hk hn hw hs).trans (Nat.mul_le_mul_right _ hc)
  have hp : 2^e=2^(e-1)*2 := by rw [←pow_succ,Nat.sub_add_cancel he]
  rw [hp,mul_right_comm _ 2] at hu
  omega

end Directions.Corona
