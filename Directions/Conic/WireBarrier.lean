module

public import Directions.NearMinimum.WireJoin

/-!
# A comparison principle for positive second-order differences
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Wiring

open scoped Classical
open Grid Corners Views Views.Spread Observers
variable {P A B V X Y : Finset ℂ} {S : Finset ℝ} {x y z t p q a b c d : ℂ}
    {n m k r i j l u v w g b₀ s e N M K : ℕ}


variable {f g h : ℕ → ℝ} {u₁ u₂ : ℝ}

def Rec (f : ℕ → ℝ) (c : ℝ) (n : ℕ) :=
  ∀ i, i+2≤n → f i + f (i+2) = c * f (i+1)

theorem Rec.turn (hf : Rec f u₁ n) : Rec (fun i => f (n-i)) u₁ n := by
  intro i hi
  have he := hf (n-(i+2)) (by omega)
  rw [show n-(i+2)+2=n-i by omega,show n-(i+2)+1=n-(i+1) by omega] at he
  exact (add_comm ..).trans he

theorem Rec.plus (hf : Rec f u₁ n) (hg : Rec g u₁ n) : Rec (fun i => f i + g i) u₁ n := by
  intro i hi
  dsimp
  linear_combination hf _ hi + hg _ hi

theorem Rec.mult (hf : Rec f u₁ n) (a : ℝ) : Rec (fun i => a * f i) u₁ n := by
  intro i hi
  dsimp
  linear_combination a * hf _ hi

theorem Rec.barrier (hf : Rec f u₁ n) (hg : Rec g u₂ n) (hu : u₂≤u₁)
    (hpos : ∀ i≤n, 0<f i) (hpos' : ∀ i≤n, 0<g i) (h₀ : f 0≤g 0) (hₙ : f n≤g n)
    (hi : i≤n) : f i≤g i := by
  let R (j : ℕ) := f j / g j
  have high (j : ℕ) (hj : j≤n) : 1 < R j ↔ g j < f j := by
    rw [show R j=f j/g j from rfl,lt_div_iff₀ (hpos' _ hj),one_mul]
  have step (j : ℕ) (hj : j+2≤n) (hs : R j<R (j+1)) : R (j+1)<R (j+2) := by
    by_contra! he
    have ha := hpos' j (by omega)
    have hb := hpos' (j+1) (by omega)
    have hc := hpos' (j+2) hj
    have hs' := (div_lt_div_iff₀ ha hb).mp hs
    have he' := (div_le_div_iff₀ hc hb).mp he
    have hd := mul_le_mul_of_nonneg_right hu (mul_pos (hpos (j+1) (by omega)) hb).le
    have : 0 < (0:ℝ) := by
      linear_combination -g (j+1)*hf j hj + f (j+1)*hg j hj + hs' + he' + hd
    exact lt_irrefl _ this
  have low₀ : R 0≤1 := le_of_not_gt fun e => h₀.not_gt ((high 0 (by omega)).mp e)
  have climb (j : ℕ) (hj : j+1≤n) (hh : 1 < R (j+1)) : R j<R (j+1) := by
    induction j with
    | zero => exact low₀.trans_lt hh
    | succ j ih =>
      by_contra! he
      exact he.not_gt (step j hj (ih (by omega) (hh.trans_le he)))
  have low (j : ℕ) (hj : j≤n) : R j ≤ 1 := by
    induction hj using Nat.decreasingInduction with
    | self => exact le_of_not_gt fun he => hₙ.not_gt ((high n le_rfl).mp he)
    | of_succ j hj ih =>
      by_contra! he
      cases j with
      | zero => exact low₀.not_gt he
      | succ j => exact ih.not_gt (he.trans (step j hj (climb j (by omega) he)))
  exact le_of_not_gt (fun he => (low i hi).not_gt ((high i hi).mpr he))

theorem Rec.translate (hf : Rec f u₁ n) (hi : i+m≤n) : Rec (fun j => f (i+j)) u₁ m := by
  intro j hj
  simpa only [Nat.add_assoc] using hf (i+j) (by omega)

theorem Rec.compare (hf : Rec f u₁ 7) (hg : Rec g u₂ 7) (hu : u₂≤u₁)
    (hpos : ∀ i≤7, 0<f i) (hpos' : ∀ i≤7, 0<g i) (h₀ : f 0=g 0) (h₇ : f 7≤f 0) :
    f 1+f 2+f 3 ≤ g 1+g 2+g 3+g 4+g 5+g 6 := by
  have he (i : ℕ) := hf.barrier (i:=i) (hg.plus hg.turn) hu hpos
    (fun i hi => add_pos (hpos' _ hi) (hpos' _ (by omega)))
    (by dsimp; linarith [hpos' 7 le_rfl]) (by dsimp;linarith [hpos' 7 le_rfl])
  have a := he (i:=1) (by decide)
  have b := he (i:=2) (by decide)
  have c := he (i:=3) (by decide)
  norm_num at a b c
  linarith

def dif (f : ℕ → ℝ) (i : ℕ) := f (i+1) - f i

def flipView (f : ℕ → ℝ) (i : ℕ) := -f (15-i)

theorem flip_dif (f : ℕ → ℝ) (hi : i≤14) : dif (flipView f) i=dif f (14-i) := by
  rw [dif,dif,flipView,flipView,show 14-i+1=15-i by omega,show 15-(i+1)=14-i by omega]
  ring

theorem flip_rec (hf : Rec (dif f) u₁ 14) : Rec (dif (flipView f)) u₁ 14 := by
  intro i hi
  rw [flip_dif _ (by omega),flip_dif _ (by omega),flip_dif _ (by omega)]
  exact hf.turn _ hi

def Asc (f : ℕ → ℝ) := ∀ i≤14, 0<dif f i

theorem Asc.less (hf : Asc f) (hij : i<j) (hj : j≤15) : f i<f j := by
  induction j, hij using Nat.le_induction with
  | base => exact sub_pos.mp (hf i (by omega))
  | succ j _ ih => exact (ih (by omega)).trans (sub_pos.mp (hf j (by omega)))

theorem Asc.flip (hf : Asc f) : Asc (flipView f) := by
  intro i hi
  rw [flip_dif f hi]
  exact hf _ (by omega)

theorem Asc.compare (hf : Asc f) (hg : Asc g)
    (hr : Rec (dif f) u₁ 14) (hr' : Rec (dif g) u₂ 14) (hu : u₂≤u₁)
    (h₇ : f 7=g 7) (h₈ : f 8=g 8) (hc : dif f 14≤dif f 7) :
    f 11≤g 15 := by
  have ha := (hr.translate (i:=7) (by decide : 7+7≤14)).compare
    (hr'.translate (by decide : 7+7≤14)) hu
    (fun i hi => hf _ (by omega)) (fun i hi => hg _ (by omega))
    (by norm_num [dif,h₇,h₈]) hc
  norm_num [dif] at ha
  linarith [hg.less (by decide : 14<15) le_rfl]

end Wiring

end Directions
