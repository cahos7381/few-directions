/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Mixed.MixedTrack

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace IndexedSpokes

variable (C : IndexedSpokes) {l : ℤ} {t k : ℕ}

def startList (l : ℤ) (t : ℕ) :=
  t :: (List.range (C.s-1)).map (fun k => C.d (l+((k+1:ℕ):ℤ)))

theorem start_length (l : ℤ) (t : ℕ) : (C.startList l t).length=C.s := by
  have := C.two
  rw [startList,List.length_cons,List.length_map,List.length_range]
  omega

theorem start_n (h : 0 < k) (hk : k < C.s) : n (C.startList l t) k = C.d (l+k) := by
  cases k with
  | zero => omega
  | succ k =>
    rw [startList,n,List.getElem?_cons_succ,List.getElem?_map,
      List.getElem?_range (by omega)]
    rfl

theorem start_span (ht : 0 < t) (hd : t ≤ C.d l) : C.Span l (C.startList l t) false where
  two := by rw [C.start_length];exact C.two
  len := (C.start_length l t).le
  pos := by
    intro i hi
    rw [C.start_length] at hi
    rcases Nat.eq_zero_or_pos i with rfl|h
    · exact ht
    rw [C.start_n h hi]
    exact C.d_pos _
  le := by
    intro i hi
    rw [C.start_length] at hi
    rcases Nat.eq_zero_or_pos i with rfl|h
    · rw [Nat.cast_zero,add_zero]
      exact hd
    exact (C.start_n h hi).le
  eq := by
    intro i hi h
    rw [C.start_length] at hi
    exact C.start_n (h.resolve_right (by decide)) (by omega)

theorem start_sum (ht : 0 < t) (hd : t ≤ C.d l) :
    (C.startList l t).sum + C.d l = C.weight + t := by
  have hs := C.two
  exact (C.start_span ht hd).closed_sum (C.start_length _ _)
    (C.start_n (by rw [C.start_length];omega) (by rw [C.start_length];omega))

theorem choose_span (ht : 0 < t) (hd : t ≤ C.d l)
    (hk : 1 ≤ k) (hw : C.d l+k ≤ C.weight) :
    ∃ m : List ℕ, C.Span l m false ∧ n m 0=t ∧ m.sum=t+k := by
  induction k, hk using Nat.le_induction with
  | base =>
    refine ⟨[t,1],?_,rfl,by simp⟩
    refine ⟨Nat.le_refl 2,C.two,?_,?_,?_⟩
    · intro i hi
      change i < 2 at hi
      interval_cases i
      · exact ht
      exact Nat.zero_lt_one
    · intro i hi
      change i < 2 at hi
      interval_cases i
      · rw [Nat.cast_zero,add_zero];exact hd
      exact C.d_pos _
    intro i hi h
    change i+1 < 2 at hi
    have := h.resolve_right (by decide)
    omega
  | succ j hj ih =>
    obtain ⟨m,W,h₀,hs⟩ := ih (by omega)
    obtain ⟨r,V,_,hv,hf⟩ := W.grow (by omega)
    exact ⟨r,V,hf.trans h₀,by omega⟩

namespace Span

variable {C : IndexedSpokes} {m : List ℕ} {f : Bool} (W : C.Span l m f)
include W

theorem single_next (hu : C.d (l+1)=1) : n m 1=1 := by
  have hm := W.two
  have hl := W.pos 1 (by omega)
  have hh := W.le 1 (by omega)
  rw [Nat.cast_one,hu] at hh
  omega

theorem length_three (h : n m 0 + n m 1 < m.sum) : 3 ≤ m.length := by
  by_contra! hn
  have hm := W.two
  rw [n_sum,show m.length=2 by omega,sum_range_succ,sum_range_succ,sum_range_zero,zero_add] at h
  exact h.false

end Span

theorem lambda_two_or_three (S : MixedSymbolic) (hs : 3 ≤ C.s) (ht : C.T=1)
    (hn : ¬C.FourSingles) (hw : 25 ≤ C.weight)
    (hd : 1 < C.d l) (hu : C.d (l+1)=1) (hl : C.d l+3 ≤ C.weight) :
    (C.chartPt l 0 1).re=2 ∨ (C.chartPt l 0 1).re=3 := by
  by_cases h : C.d l+9 ≤ C.weight
  · have W := C.start_span (t:=2) (by decide) hd
    apply S.short (W.window ht hn) rfl (W.single_next hu) (by rwa [C.start_length])
    have := C.start_sum (t:=2) (by decide) hd
    omega
  have hd' : 6 ≤ C.d l := by omega
  have W := C.start_span (t:=6) (by decide) hd'
  apply S.long (W.window ht hn) rfl (W.single_next hu) (by rwa [C.start_length])
  have := C.start_sum (t:=6) (by decide) hd'
  omega

end IndexedSpokes

end Directions.Critical
