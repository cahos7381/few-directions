module

public import Directions.Conic.SpinBare

/-!
# The unbalanced case with one complete reflection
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

def FreeEnds (A : Finset ℂˣ) (s : ℂˣ) := ∀ x∈defect A s, -x∉defect A s

def PairedEnds (A : Finset ℂˣ) (s : ℂˣ) := ∀ x∈defect A s, -x∈defect A s

theorem paired_of_pair (hs : (defect A s).card≤2) (h : ¬FreeEnds A s) :
    PairedEnds A s := by
  unfold FreeEnds at h
  push Not at h
  obtain ⟨x,hx,hy⟩ := h
  have ht : ({-x,x} : Finset ℂˣ) = defect A s :=
    eq_of_subset_of_card_le (by rw [insert_subset_iff,singleton_subset_iff];exact ⟨hy,hx⟩) (by simpa [neg_diff x] using hs)
  intro z hz
  rw [←ht] at hz ⊢
  rcases mem_insert.mp hz with rfl|hz
  · simp
  rw [mem_singleton.mp hz]
  exact mem_insert_self ..

theorem always (h : (defect A s).card=0) (hu : u∈A) : s/u∈A :=
  outside hu (by rw [card_eq_zero.mp h];simp)

structure Unbalanced (A : Finset ℂˣ) (s t : ℂˣ) : Prop where
  base : SmallHoles A t t
  fst : (defect A s).card≤2
  snd : (defect A t).card=0
  free : FreeEnds A s

theorem Unbalanced.track (h : Unbalanced A s t) : Track A s t := by
  have h₀ := h.base.size
  have h₁ := h.fst
  have h₂ := h.snd
  have hm {v : ℂˣ} (hv : v∈A/A) :
      2<(pairsAt A v).card ∨ ∃ y∈pairsAt A v, s/y∈A := by
    have hl := pairs_large hv
    by_cases hn : 2<(pairsAt A v).card
    · exact .inl hn
    have hn' : (pairsAt A v).card=2 := by omega
    obtain ⟨y,hy⟩ := card_pos.mp (show 0<(pairsAt A v).card by omega)
    obtain ⟨ha,hb⟩ := h.base.both hn' hy
    by_cases hh : y∈defect A s
    · have hc := owners_sub (h.base.twin ha)
      have hd := owners_sub (h.base.twin hb)
      exact .inr ⟨_,mem_filter.mpr ⟨hc,by rwa [mul_neg]⟩,outside hc (h.free _ hh)⟩
    exact .inr ⟨_,hy,outside (owners_sub ha) hh⟩
  constructor
  · intro v hv
    rcases hm hv with hh|⟨y,hy,he⟩
    · exact step_of_many (by omega)
    simpa [div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using
      div_mem_div (mem_filter.mp hy).2 (always h₂ he)
  intro v hst hv
  rcases hm hv with hh|⟨y,hy,he⟩
  · exact side_of_many (by omega) hst
  obtain ⟨ha,hb⟩ := mem_filter.mp hy
  by_cases hu : s/y=v*y
  · have hn : t/(v*y)≠y := by
      intro hi
      apply hst
      calc
        _ = (s/y)*y := (div_mul_cancel s y).symm
        _ = y*(v*y) := by rw [hu,mul_comm]
        _ = t := by nth_rw 1 [←hi];rw [div_mul_cancel]
    exact .inr (mem_restricted.mpr ⟨_,always h₂ hb,_,ha,hn,by
      rw [div_mul_eq_div_div,div_mul_cancel]⟩)
  exact .inl (mem_restricted.mpr ⟨_,he,_,hb,hu,by rw [mul_comm v,←mul_assoc,div_mul_cancel]⟩)

end Turn

end Directions
