module

public import Addenda.Counting.Corona28ReflectionStrict

/-!
# All equality conditions at the four smallest nontrivial ranks
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate Pointwise Classical

namespace Directions.Corona

open Phase Turn Turn.Petals Turn.Shapes Turn.Rim Bands Bands.Critical

variable {P Q U V X Y C D T S A B : Finset ℂ} {h q k r n m e : ℕ} {a b c d g v z x y : ℂ}


theorem small_catalogue (ht : UnitSet T) (hr : RigidChoice T) (hk : 2*k=T.card+1)
    (hs : ¬Punctured T k) (hk' : 3≤k) (hl : k≤6) :
    (catalogue T).card≤4 ∧ (¬Reflected T → (catalogue T).card≤2) := by
  have cap := (second_max ht hr hk hs ⟨hk',by omega⟩).1
  have hc : secondCount k≤4 := by
    by_cases h : k=3
    · rw [h,secondCount]
      simp [Critical.word_one]
    interval_cases k <;> first | omega | decide
  refine ⟨cap.trans hc,fun ha => ?_⟩
  by_cases hh : k=6
  · subst k
    rcases asymmetric_fifth ht hr hk (by decide) ha with ⟨_,w⟩|h
    · rw [w.value (by decide),show 6/3=2 by decide,primitive_two]
    exact h
  rcases (catalogue T).eq_empty_or_nonempty with h|⟨A,hA⟩
  · rw [h,card_empty];omega
  have f := (in_catalogue ht (by exact ⟨k-1,by omega⟩)).mp hA
  have he : A.card/3=1 := by have := f.width;omega
  have h := asymmetric_third f hr ha
  rwa [he,pow_one] at h

theorem two_root_long (ht : UnitSet T) (hr : RigidChoice T) (hk : 2*k=T.card+1)
    (hs : ¬Punctured T k) (hk' : 2≤k) (hm : Reflected T)
    (hc : (catalogue T).card=2) : LongTest T k := by
  obtain ⟨A,hA⟩ := card_pos.mp (show 0<(catalogue T).card by omega)
  have f := (in_catalogue ht (by exact ⟨k-1,by omega⟩)).mp hA
  have he : A.card=k := by have := f.width;omega
  have hp : ¬Punctured T A.card := by rwa [he]
  have hw := (reflection_criterion ht f hr (by omega) hp hm).mpr hc
  rw [←he]
  exact ((reflected_iff_long f hr (by omega) hp).mp hw).test f (by omega)

/-- At ranks three through six the equality case depends on whether there
are any deletions. A reflected two-root support ties only for a complete sample. -/
theorem small_affine (ht : UnitSet T) (hr : RigidChoice T) (hh : 0<h)
    (hk : 2*k=T.card+1) (hn : large n T.card) (hw : T.card*h+7≤2*n)
    (hs : ¬Punctured T k) (hl : n≤k*h) (hk' : 3≤k) (hu : k≤6) :
    (Bands.fibre T h n).ncard≤Bands.turns (k*h) h n ∧
    ((Bands.fibre T h n).ncard=Bands.turns (k*h) h n ↔
      (catalogue T).card=4 ∨ ((catalogue T).card=2 ∧ (¬Reflected T ∨ n=k*h))) := by
  obtain ⟨h₁,h₂⟩ := small_catalogue ht hr hk hs hk' hu
  have hp := turns_positive hh (by omega : 0<k) hl
  rcases lt_trichotomy (catalogue T).card 2 with hc|hc|hc
  · have hz := (Critical.upper ht hr hh hk hn hw hs).trans_lt
      (Nat.mul_lt_mul_of_pos_right hc hp)
    omega
  · have hz := Critical.upper ht hr hh hk hn hw hs
    rw [hc] at hz
    refine ⟨by omega,?_⟩
    by_cases hm : Reflected T
    · have hs' := two_root_long ht hr hk hs (by omega) hm hc
      have hmul := congrArg (·*h) hk
      rw [mul_assoc,Nat.add_mul,one_mul] at hmul
      have hwide : (2*k-1)*h<2*n := by rw [show 2*k-1=T.card by omega];omega
      rw [affine_long ht hr hh hk hn hw hs hl hs',
        long_equality (by omega) (by have := hn.1;omega) (by omega) hwide hl]
      simp [hc,hm]
    have hf := affine_pairs ht hr hh hk hn hw hs hm
    rw [hc] at hf
    exact iff_of_true (by omega) (.inr ⟨hc,.inl hm⟩)
  have hm := not_not.mp (mt h₂ (not_le_of_gt hc))
  have hf := affine_many ht hr hh hk hn hw hs (by omega) hc
  rw [ite_eq_left hm] at hf
  have he := Nat.mul_le_mul_right (Bands.turns (k*h) h n) h₁
  refine ⟨by omega,fun h => .inl ?_,?_⟩
  · rw [h,mul_comm] at hf
    exact (Nat.mul_right_cancel hp hf).symm
  rintro (h|⟨h,_⟩)
  · rw [h] at hf
    omega
  omega

end Directions.Corona
