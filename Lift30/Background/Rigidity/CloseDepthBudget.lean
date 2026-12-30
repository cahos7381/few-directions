module

public import Lift30.Background.Rigidity.CloseDepthReverse

/-!
# The odd order of the ratio of the absent labels is strictly below the vacancy count
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Rim

open scoped Classical Pointwise
open Wiring Turn Phase Shapes
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v α β δ : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f N H J d : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}
open Real (pi)

variable {U B C : Finset ℂ}
open Turn.Margin


theorem Pair.chosen (f : Pair S r d δ) (hr : 1<r) : (choices S d).Nonempty := by
  rw [←card_pos,f.slice.size];omega

theorem Pair.steps (f : Pair S r d δ) (h : Certificate S j) :
    ∃ g, Hop g (2*r*d) ∧ (breaks S g).card≤j := by
  obtain ⟨s,hs,t,ht,he,hf,hv⟩ := h
  exact ⟨_,f.hop hs ht ⟨he,hf⟩,by have := breaks_bound f.border.unit s t;omega⟩

theorem Pair.breaks_least (f : Pair S r d δ) (hr : 1<r) (hg : Hop g (2*r*d)) :
    d≤(breaks S g).card := by
  obtain ⟨v,hv⟩ := f.chosen hr
  obtain ⟨k,hk⟩ := f.trip hg hv
  have := hk.bound (hg.ne f.hp)
  rwa [f.loaded hv] at this

theorem Pair.charge (f : Pair S r d δ) (hr : 1<r) (h : Certificate S j) : d≤j := by
  obtain ⟨g,hg,hj⟩ := f.steps h
  exact (f.breaks_least hr hg).trans hj

theorem Pair.vacancy_bound (f : Pair S r d δ) (hr : 1<r) (h : Attained S j) : d<j := by
  by_cases hj : j<S.card
  · have hl := f.charge hr (h.extract f.border.unit hj)
    obtain ⟨P,F,i,hF,hx,hv⟩ := h
    have he : OnEllipse P := by
      refine ⟨F,fun _ hy => f.border.unit _ ?_⟩
      rw [←hF];exact mem_image_of_mem F hy
    have ho : Odd d := f.odd
    have ht : Even j := hv ▸ Petals.even_vacancies ⟨he.general,hx⟩ i
    exact lt_of_le_of_ne hl (fun h' => Nat.not_even_iff_odd.mpr ho (h' ▸ ht))
  have := f.size_exact
  have := Nat.mul_le_mul_right d (show 1≤r by omega)
  omega

theorem Pair.three (f : Pair S r d δ) (hr : 1<r) (h : Attained S j) (hj : j≤4) :
    d=3 ∧ j=4 := by
  have := f.vacancy_bound hr h
  have := f.depth
  obtain ⟨a,ha⟩ := f.odd
  omega

end Turn.Rim

end Directions
