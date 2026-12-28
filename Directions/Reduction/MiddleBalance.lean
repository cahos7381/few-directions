module

public import Directions.Reduction.MiddleRays

/-!
# The median cut yields a balanced center
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Median

open scoped Classical
open Wiring Ungar
variable {P Q A B V : Finset ℂ} {x y z p q a b c : ℂ}
  {m n k i j l r s h : ℕ} {f g : ℂ → ℕ} {E : Finset ℕ}

theorem sign (hp : sep P) (he : Edge P i a x) (hy : y∈P) :
    (y ∈ forward P a x ↔ tick P a y = i ∧
      ((a.re < x.re ∧ a.re < y.re) ∨ (x.re < a.re ∧ y.re < a.re))) ∧
    (y ∈ backward P a x ↔ tick P a y = i ∧
      ((a.re < x.re ∧ y.re < a.re) ∨ (x.re < a.re ∧ a.re < y.re))) := by
  have hne := hp.ne he.fst he.snd he.ne
  simp only [forward,backward,mem_filter,hy,true_and]
  have sgn (r : ℝ) (h : y-a=r • (x-a)) (hr : r≠0) :
      (0 < r ↔ ((a.re < x.re ∧ a.re < y.re) ∨ (x.re<a.re ∧ y.re<a.re))) ∧
      (r < 0 ↔ ((a.re < x.re ∧ y.re < a.re) ∨ (x.re<a.re ∧ a.re<y.re))) := by
    have hd := congrArg Complex.re h
    rw [sub_re,smul_re,smul_eq_mul,sub_re] at hd
    rw [←sub_pos (a:=y.re) (b:=a.re),←sub_neg (a:=y.re) (b:=a.re),hd,
      mul_pos_iff,mul_neg_iff,sub_pos,sub_neg]
    rcases lt_or_gt_of_ne hne with h'|h' <;> rcases lt_or_gt_of_ne hr with h₁|h₁ <;>
      simp [h',h'.not_gt,h₁,h₁.not_gt]
  constructor
  · constructor
    · rintro ⟨r,hr,hd⟩
      exact ⟨((along hp he hy).mpr ⟨r,hr.ne',hd⟩).2,(sgn _ hd hr.ne').1.mp hr⟩
    rintro ⟨ht,hs⟩
    obtain ⟨r,hr,hd⟩ := (along hp he hy).mp ⟨by rintro rfl;simp at hs,ht⟩
    exact ⟨r,(sgn _ hd hr).1.mpr hs,hd⟩
  constructor
  · rintro ⟨r,hr,hd⟩
    exact ⟨((along hp he hy).mpr ⟨r,hr.ne,hd⟩).2,(sgn _ hd hr.ne).2.mp hr⟩
  rintro ⟨ht,hs⟩
  obtain ⟨r,hr,hd⟩ := (along hp he hy).mp ⟨by rintro rfl;simp at hs,ht⟩
  exact ⟨r,(sgn _ hd hr).2.mpr hs,hd⟩

theorem pair_balance (hp : sep P) (he' : Edge P i a x) :
    (forward P a x).card=(backward P a x).card ↔ (right P a i).card = (left P a i).card := by
  rcases lt_or_gt_of_ne (hp.ne he'.fst he'.snd he'.ne) with h|h
  · have hu : forward P a x=right P a i ∧ backward P a x=left P a i := by
      constructor <;> ext y <;> by_cases hy : y ∈ P
      · rw [(sign hp he' hy).1]
        simp [right,h,h.not_gt,hy,and_comm]
      · simp [right,forward,hy]
      · rw [(sign hp he' hy).2]
        simp [left,h,h.not_gt,hy,and_comm]
      simp [left,backward,hy]
    rw [hu.1,hu.2]
  have hu : forward P a x=left P a i ∧ backward P a x=right P a i := by
    constructor <;> ext y <;> by_cases hy : y ∈ P
    · rw [(sign hp he' hy).1]
      simp [left,h,h.not_gt,hy,and_comm]
    · simp [left,forward,hy]
    · rw [(sign hp he' hy).2]
      simp [right,h,h.not_gt,hy,and_comm]
    simp [right,backward,hy]
  rw [hu.1,hu.2,eq_comm]

theorem Sharp.balanced (H : Sharp P h) (ha : a∈P) (he : slot P 0 a = h) : Balanced P a := by
  refine ⟨ha,fun x hx hne => ?_⟩
  let i := tick P a x
  have he' : Edge P i a x := ⟨ha,hx,hne.symm,rfl⟩
  have hi := he'.bound
  rw [H.dirs] at hi
  have hb := H.balance ha he hi
  exact (pair_balance H.proj he').mpr hb

end Median

end Directions
