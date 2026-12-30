module

public import Addenda.Counting.Corona28RunnerFive

/-!
# Second maxima and all equality supports for nine residue classes modulo twelve
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate Pointwise Classical

namespace Directions.Corona

open Phase Turn Turn.Petals Turn.Shapes Turn.Rim Bands Bands.Critical

variable {U V X Y C D T S A B : Finset ℂ} {h q k r : ℕ} {a b c d g z x y : ℂ}


/-- Admissible indices for the exact second-maximum table below. -/
def SecondIndex (k : ℕ) := 3≤k ∧ (k%3≠2 ∨ k%4=1)

/-- This table is asserted only for SecondIndex k. -/
def secondCount (k : ℕ) :=
  if k%3=0 then
    if k=6 then 4 else if k=9 then 8 else (primitiveWords (k/3)).card
  else if k%3=1 then 2^(k/3+1) else 2^(k/4+1)

def RotatedFringe (T : Finset ℂ) (h r : ℕ) :=
  ∃ a:ℂ, ‖a‖=1 ∧ T=shift a (fringe h r)

/-- The rotation classes attaining secondCount k, for SecondIndex k. -/
def SecondModel (T : Finset ℂ) (k : ℕ) :=
  if k%3=0 then
    if k=3 then FiveForm T
    else if k=6 then RotatedFringe T 5 1
    else if k=9 then RotatedFringe T 4 2
    else TripleForm T (k/3)
  else if k%3=1 then RotatedFringe T 3 (k/3)
  else RotatedFringe T 4 (k/4)

/-- Exact runner-up bound and all equality models among the rigid
supports of odd size 2k−1 excluding the single-hole polygon. -/
theorem second_max (ht : UnitSet T) (hr : RigidChoice T) (hw : 2*k=T.card+1)
    (hn : ¬Punctured T k) (hk : SecondIndex k) :
    (catalogue T).card≤secondCount k ∧ ((catalogue T).card=secondCount k ↔ SecondModel T k) := by
  obtain ⟨hp,hr'⟩ := hk
  unfold secondCount SecondModel
  by_cases h : k%3=0
  · rw [ite_eq_left h,ite_eq_left h]
    by_cases h₃ : k=3
    · subst k
      rw [ite_eq_left rfl,ite_eq_right (by decide : (3:ℕ)≠6),ite_eq_right (by decide : (3:ℕ)≠9),
        show 3/3=1 by decide,Critical.word_one]
      exact three_best ht hr hw hn
    rw [ite_eq_right h₃]
    by_cases h₆ : k=6
    · subst k
      rw [ite_eq_left rfl,ite_eq_left rfl]
      exact six_best ht hr hw hn
    rw [ite_eq_right h₆,ite_eq_right h₆]
    by_cases h₉ : k=9
    · subst k
      rw [ite_eq_left rfl,ite_eq_left rfl]
      exact nine_best ht hr hw hn
    rw [ite_eq_right h₉,ite_eq_right h₉]
    exact third_best ht hr (by rwa [show 3*(k/3)=k by omega]) (by rwa [show 3*(k/3)=k by omega])
      (by omega)
  rw [ite_eq_right h,ite_eq_right h]
  by_cases h₁ : k%3=1
  · rw [ite_eq_left h₁,ite_eq_left h₁]
    exact third_one_best ht hr (by rwa [show 3*(k/3)+1=k by omega])
      (by rwa [show 3*(k/3)+1=k by omega]) (by omega)
  rw [ite_eq_right h₁,ite_eq_right h₁]
  exact quarter_best ht hr hw hn (by omega) (by omega)

/-- The table is attained at every index in its stated domain. -/
theorem second_attained (hk : SecondIndex k) :
    ∃ T:Finset ℂ, UnitSet T ∧ RigidChoice T ∧ ¬Punctured T k ∧ 2*k=T.card+1 ∧
      (catalogue T).card=secondCount k := by
  obtain ⟨hp,hr⟩ := hk
  have hf (h r : ℕ) (hh : 3≤h) (hr : 0<r) (he : r*h+1=k) (hc : secondCount k=2^(r+1)) :
      ∃ T:Finset ℂ, UnitSet T ∧ RigidChoice T ∧ ¬Punctured T k ∧ 2*k=T.card+1 ∧
        (catalogue T).card=secondCount k := by
    obtain ⟨hu,hr',hn,hw,hc'⟩ := fringe_exact hh hr
    rw [he] at hn hw
    exact ⟨_,hu,hr',hn,hw.symm,hc'.trans hc.symm⟩
  by_cases h : k%3=0
  · by_cases h₆ : k=6
    · subst k;exact hf 5 1 (by decide) (by decide) rfl rfl
    by_cases h₉ : k=9
    · subst k;exact hf 4 2 (by decide) (by decide) rfl rfl
    obtain ⟨T,hu,hr',hn,hw,hc⟩ := runner_exists (by omega : 0<k/3)
    rw [show 3*(k/3)=k by omega] at hn
    exact ⟨T,hu,hr',hn,by omega,by rw [secondCount,ite_eq_left h,ite_eq_right h₆,ite_eq_right h₉,hc]⟩
  by_cases h₁ : k%3=1
  · exact hf 3 (k/3) (by decide) (by omega) (by omega)
      (by rw [secondCount,ite_eq_right h,ite_eq_left h₁])
  exact hf 4 (k/4) (by decide) (by omega) (by omega) (by rw [secondCount,ite_eq_right h,ite_eq_right h₁])

theorem second_strict (hk : SecondIndex k) :
    2*secondCount k < (primitiveWords k).card := by
  obtain ⟨T,hu,hr,hn,hw,hc⟩ := second_attained hk
  rw [←hc]
  exact Critical.strict hu hr hw hk.1 hn

end Directions.Corona
