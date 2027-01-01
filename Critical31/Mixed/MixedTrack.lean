/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Mixed.MixedGrow

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace IndexedSpokes

/-- A closed-loop obstruction uses only a rank, a common vector in the
ambient frame, and the last occupied spoke and point of the state. -/
def Tracked (C : IndexedSpokes) (G : MixedGraph) (r : ℕ) (x : ℂ) (j : ℤ) (b : ℕ) : Prop :=
  ∃ (l : ℤ) (m : List ℕ), C.Span l m true ∧
    G.State m (C.chartPt l) r (frame (C.p l) (C.p (l+1)) x) ∧
    j=l+((m.length-1:ℕ):ℤ) ∧ b=n m (m.length-1)

def Active (C : IndexedSpokes) (G : MixedGraph) (r : ℕ) : Prop :=
  ∃ (l : ℤ) (m : List ℕ) (z : ℂ), C.Span l m true ∧ G.State m (C.chartPt l) r z

namespace Tracked

variable {C : IndexedSpokes} {G : MixedGraph} {r : ℕ} {x : ℂ} {j : ℤ} {b : ℕ}

theorem positive (h : C.Tracked G r x j b) : 0 < det x (C.p j) := by
  obtain ⟨l,m,_,h₀,rfl,_⟩ := h
  have hp := G.pos h₀
  rw [chartPt_zero,window,frame_det (C.adj_pos _).ne'] at hp
  exact (div_pos_iff_of_pos_right (C.adj_pos _)).mp hp

theorem bound (h : C.Tracked G r x j b) : b ≤ C.d j := by
  obtain ⟨l,m,W,_,rfl,rfl⟩ := h
  exact W.le _ (by have := W.two;omega)

theorem step (h : C.Tracked G r x j b) (hw : 25 ≤ C.weight)
    (ht : C.T=1) (hf : ¬C.FourSingles)
    (hmin : ∀ s, C.Active G s → r ≤ s) :
    C.Tracked G r x (j+1) 1 ∨ C.Tracked G r x j (b+1) := by
  obtain ⟨l,m,W,H,rfl,rfl⟩ := h
  have hlen := W.two
  have hs := (G.bound H).2
  obtain ⟨m',W',hg⟩ := W.grow_full rfl (by omega)
  obtain ⟨k,r',z',hk,H',ht'⟩ := G.step H (W'.window ht hf) hg
  have V := W'.drop k hk (Or.inr rfl)
  rw [C.shift_chart] at H'
  have hr := hmin r' ⟨_,_,_,V,H'⟩
  obtain ⟨he,hz⟩ := ht'.resolve_left (not_lt.mpr hr)
  rw [he,hz,C.shift_frame] at H'
  have hm : C.Tracked G r x (l+((m'.length-1:ℕ):ℤ)) (n m' (m'.length-1)) := by
    refine ⟨_,_,V,H',?_,?_⟩
    · rw [List.length_drop]
      omega
    · rw [n_drop,List.length_drop,show k+(m'.length-k-1)=m'.length-1 by omega]
  rcases hg with rfl|rfl
  · left
    rw [List.length_append,List.length_singleton,Nat.add_sub_cancel,n_end] at hm
    rwa [show l+((m.length-1:ℕ):ℤ)+1=l+m.length by omega]
  right
  rw [List.length_append,List.length_singleton,Nat.add_sub_cancel,List.length_dropLast,
    n_replace_last] at hm
  exact hm

theorem advance (h : C.Tracked G r x j b) (hw : 25 ≤ C.weight)
    (ht : C.T=1) (hf : ¬C.FourSingles)
    (hmin : ∀ s, C.Active G s → r ≤ s) : C.Tracked G r x (j+1) 1 := by
  by_contra hn
  have hh (k : ℕ) : C.Tracked G r x j (b+k) := by
    induction k with
    | zero => exact h
    | succ k ih => exact (ih.step hw ht hf hmin).resolve_left hn
  have := (hh (C.d j+1)).bound
  omega

end Tracked

theorem frame_onto {a b : ℂ} (h : det a b ≠ 0) (z : ℂ) :
    ∃ x : ℂ, frame a b x = z := by
  refine ⟨z.re • a+z.im • b,?_⟩
  rw [frame_add,frame_smul,frame_smul,frame_first h,frame_second h]
  apply Complex.ext <;> simp

theorem no_active (C : IndexedSpokes) (G : MixedGraph)
    (hw : 25 ≤ C.weight) (ht : C.T=1) (hf : ¬C.FourSingles)
    (h : ∃ r, C.Active G r) : False := by
  let r := Nat.find h
  have hmin (s : ℕ) (hs : C.Active G s) : r ≤ s := Nat.find_min' h hs
  obtain ⟨l,m,z,W,H⟩ := (show C.Active G r from Nat.find_spec h)
  obtain ⟨x,rfl⟩ := frame_onto (C.adj_pos l).ne' z
  let j := l+((m.length-1:ℕ):ℤ)
  have h₀ : C.Tracked G r x j (n m (m.length-1)) := ⟨l,m,W,H,rfl,rfl⟩
  have hh (i : ℕ) : ∃ b, C.Tracked G r x (j+i) b := by
    induction i with
    | zero => exact ⟨_,by simpa only [Nat.cast_zero,add_zero] using h₀⟩
    | succ i ih =>
      obtain ⟨b,hb⟩ := ih
      rw [Nat.cast_succ,←add_assoc]
      exact ⟨_,hb.advance hw ht hf hmin⟩
  obtain ⟨_,he⟩ := hh C.s
  have hn := he.positive
  rw [C.turn,det_neg_right] at hn
  linarith [h₀.positive]

end IndexedSpokes

end Directions.Critical
