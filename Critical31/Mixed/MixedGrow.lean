/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Mixed.MixedShape

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace IndexedSpokes.Span

variable {C : IndexedSpokes} {l : ℤ} {m : List ℕ} {f : Bool} (W : C.Span l m f)
include W

theorem lengthen (h : m.length < C.s)
    (he : n m (m.length-1) = C.d (l+((m.length-1:ℕ):ℤ))) :
    C.Span l (m++[1]) f := by
  have ht := W.two
  have hn : (m++[1]).length = m.length+1 := by simp
  refine ⟨by omega,by omega,?_,?_,?_⟩
  · intro i hi
    rcases lt_or_eq_of_le (show i ≤ m.length by omega) with hl|rfl
    · rw [n_append hl]
      exact W.pos i hl
    rw [n_end]
    decide
  · intro i hi
    rcases lt_or_eq_of_le (show i ≤ m.length by omega) with hl|rfl
    · rw [n_append hl]
      exact W.le i hl
    rw [n_end]
    exact C.d_pos _
  intro i hi hf
  rw [n_append (by omega)]
  by_cases hh : i=m.length-1
  · rwa [hh]
  exact W.eq _ (by omega) hf

theorem increase (h : n m (m.length-1) < C.d (l+((m.length-1:ℕ):ℤ))) :
    C.Span l (m.dropLast++[n m (m.length-1)+1]) f := by
  have ht := W.two
  have hs := W.len
  have hn : (m.dropLast++[n m (m.length-1)+1]).length = m.length := by
    rw [List.length_append,List.length_dropLast,List.length_singleton]
    omega
  refine ⟨by omega,by omega,?_,?_,?_⟩
  · intro i hi
    rcases lt_or_eq_of_le (show i ≤ m.length-1 by omega) with hl|hl
    · rw [n_replace hl]
      exact W.pos i (by omega)
    rw [hl,n_replace_last]
    omega
  · intro i hi
    rcases lt_or_eq_of_le (show i ≤ m.length-1 by omega) with hl|hl
    · rw [n_replace hl]
      exact W.le i (by omega)
    rw [hl,n_replace_last]
    exact h
  intro i hi hf
  rw [n_replace (by omega)]
  exact W.eq _ (by omega) hf

theorem grow (h : m.sum + C.d l < C.weight + n m 0) :
    ∃ r : List ℕ, C.Span l r f ∧ MixedGrow m r ∧ r.sum = m.sum+1 ∧ n r 0=n m 0 := by
  have ht := W.two
  have hs := W.len
  rcases (W.le (m.length-1) (by omega)).eq_or_lt with he|he
  · have hl : m.length < C.s := hs.lt_of_ne (fun h' => h.ne (W.closed_sum h' he))
    exact ⟨_,W.lengthen hl he,Or.inl rfl,by simp,n_append (by omega) _⟩
  refine ⟨_,W.increase he,Or.inr rfl,?_,n_replace (by omega) _⟩
  rw [List.sum_append,List.sum_singleton,←add_assoc,←n_sum_last (by omega)]

theorem grow_full (hf : f = true) (h : m.sum < C.weight) :
    ∃ r : List ℕ, C.Span l r f ∧ MixedGrow m r := by
  have hs := W.two
  have he := W.eq 0 (by omega) (Or.inr hf)
  rw [Nat.cast_zero,add_zero] at he
  obtain ⟨r,H,hg,_,_⟩ := W.grow (by omega)
  exact ⟨r,H,hg⟩

end IndexedSpokes.Span

end Directions.Critical
