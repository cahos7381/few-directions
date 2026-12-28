module

public import Directions.Conic.SpinIsland

/-!
# At the even boundary only a centrally symmetric set can escape
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn

open scoped Classical Pointwise
open Wiring
variable {P Q V X : Finset ℂ} {A E : Finset ℂˣ} {s t v u : ℂˣ}
variable {x y z p q : ℂ} {a b c : ℝ} {i j k n m D W : ℕ} {F : PlaneMap}

open Phase
variable {r w d z₁ z₂ : ℂˣ}

theorem empty_both (he : (defect A s).card=0) : PairedEnds A s := by
  intro u hu
  rw [card_eq_zero.mp he] at hu
  exact (notMem_empty _ hu).elim

theorem split_defects (h : (defect A s).card+(defect A t).card≤2)
    (hu : ∀ z∈coords A, ‖z‖=1) (hs : (restricted A).card+4≤2*A.card) :
    SmallHoles A s t ∨ Unbalanced A s t ∨ Unbalanced A t s ∨
      PairedEnds A s ∧ PairedEnds A t ∧ ∃ u∈A, -u∈A := by
  by_cases h₁ : 2≤(defect A s).card
  · by_cases hh : FreeEnds A s
    · exact .inr (.inl ⟨⟨hu,hs,by omega,by omega⟩,by omega,by omega,hh⟩)
    have ht := paired_of_pair (by omega : (defect A s).card≤2) hh
    obtain ⟨u,hx⟩ := card_pos.mp (by omega : 0<(defect A s).card)
    exact .inr (.inr (.inr ⟨ht,empty_both (by omega),_,(mem_filter.mp hx).1,
      (mem_filter.mp (ht _ hx)).1⟩))
  by_cases h₂ : 2≤(defect A t).card
  · by_cases hh : FreeEnds A t
    · exact .inr (.inr (.inl ⟨⟨hu,hs,by omega,by omega⟩,by omega,by omega,hh⟩))
    have ht := paired_of_pair (by omega : (defect A t).card≤2) hh
    obtain ⟨u,hx⟩ := card_pos.mp (by omega : 0<(defect A t).card)
    exact .inr (.inr (.inr ⟨empty_both (by omega),ht,_,(mem_filter.mp hx).1,
      (mem_filter.mp (ht _ hx)).1⟩))
  exact .inl ⟨hu,hs,by omega,by omega⟩

theorem symmetric_or_complete (hP : Regular P) (hs : coords A⊆P.image F)
    (hu : ∀ z∈coords A, ‖z‖=1) (h₁ : 1∈A)
    (ha : At P i a) (hb : At P (i+1) b)
    (h₂ : (defect A (label F a)).card+(defect A (label F b)).card≤2)
    (h₃ : (restricted A).card+4≤2*A.card) :
    A*A=restricted A ∨ ∀ x∈A, -x∈A := by
  rcases split_defects h₂ hu h₃ with h|h|h|⟨he,hf,r,hr,hr'⟩
  · exact .inl (h.complete h₁ (h.track.drift hP hs hu ha hb))
  · exact .inl (h.complete h₁ (h.track.drift hP hs hu ha hb))
  · exact .inl (h.complete h₁ (h.track.reverse.drift hP hs hu ha hb).reverse)
  exact .inr (two_orbits hP hs hu ha hb he hf hr hr')

end Turn

end Directions
