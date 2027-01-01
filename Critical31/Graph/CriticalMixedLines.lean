/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Graph.CriticalMixedFailure

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Directions available for a new sum from an earlier source. -/

open IndexedSpokes.RatWindow

namespace MixCert

variable {m : List ℕ} {w : ℕ → ℕ → ℂ} {f : ℕ → ℕ → V} {full : Bool}
  {i a j b k c d : ℕ} {x y z u v : ℂ} {p q : V}

def Apart (m : List ℕ) (w : ℕ → ℕ → ℂ) (f : ℕ → ℕ → V) (j b : ℕ) :=
  ∀ i a, i < m.length → a < n m i → (i=j → a≠b) → (f i a).At (w i a)

def push (f : ℕ → ℕ → V) (j b : ℕ) (p : V) (i a : ℕ) :=
  if i=j ∧ a=b then p else f i a

theorem Apart.push (F : Apart m w f j b) (h : p.At (w j b)) :
    Fits m w (MixCert.push f j b p) := by
  intro i a hi ha
  rw [MixCert.push]
  split
  · next he =>
    obtain ⟨rfl,rfl⟩ := he
    exact h
  next he => exact F _ _ hi ha (fun h₁ h₂ => he ⟨h₁,h₂⟩)

def choices (m : List ℕ) (f : ℕ → ℕ → V) (j b i a : ℕ) : List V :=
  (List.range' i (j-i)).flatMap fun k =>
    (if i<k then [f k 0] else []) ++
    (List.range (n m k)).flatMap fun c =>
      ((List.range (if k+1=j then b else n m (k+1))).map fun d =>
        f k c+f (k+1) d) ++
      (if k+1=j then [f k c-f i a] else [])

def firstLines (m : List ℕ) (f : ℕ → ℕ → V) (j : ℕ) : List V :=
  let x := f (j-2) 0
  let y := f (j-1) (n m (j-1)-1)
  [x+y,y,y-x]

def LineFrom (D : List V) (x z : ℂ) :=
  ∃ p ∈ D, ∃ u : ℂ, p.At u ∧ u ≠ 0 ∧ det (x+z) u = 0

theorem sum_ne (h : 0 < det x y) : x+y ≠ 0 := by
  intro hh
  rw [eq_neg_of_add_eq_zero_left hh,det_neg_left,det_self,neg_zero] at h
  exact h.false

theorem diff_ne (h : 0 < det x y) : y-x ≠ 0 := by
  intro hh
  rw [sub_eq_zero.mp hh,det_self] at h
  exact h.false

theorem det_shift (h : det (x+z) (y+z) = 0) : det (x+z) (y-x) = 0 := by
  rw [show y-x = (y+z)-(x+z) by abel,det_sub_right,h,det_self,sub_zero]

variable (H : MixedFacts m w full) (F : Apart m w f j b)
include H F

theorem choices_complete (hi : i+1 < j) (ha : a < n m i)
    (hj : j < m.length) (hb : b < n m j) :
    LineFrom (choices m f j b i a) (w i a) (w j b) := by
  obtain ⟨k,hik,hkj,h|h⟩ := H.sums i a j b (by omega) hj ha hb
  · obtain ⟨hk,he⟩ := h
    have hp := H.pos k (by omega)
    refine ⟨f k 0,List.mem_flatMap.mpr ⟨k,List.mem_range'.mpr ⟨k-i,by omega,by omega⟩,?_⟩,
      w k 0,F _ _ (by omega) hp (by omega),?_,he⟩
    · exact List.mem_append.mpr (Or.inl (by simp [hk]))
    intro h₀
    have hh := H.height k 0 (by omega) (by omega) hp
    simp [h₀] at hh
  obtain ⟨c,d,hc,hd,hle,he⟩ := h
  have hf := F k c (by omega) hc (by omega)
  by_cases hh : k+1=j ∧ d=b
  · obtain ⟨hj',rfl⟩ := hh
    rw [hj'] at he
    refine ⟨f k c-f i a,List.mem_flatMap.mpr ⟨k,List.mem_range'.mpr ⟨k-i,by omega,by omega⟩,
      List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨c,List.mem_range.mpr hc,
        List.mem_append.mpr (Or.inr ?_)⟩))⟩,
      _,hf.sub (F _ _ (by omega) ha (by omega)),
      diff_ne (H.order _ _ _ _ (by omega) (by omega) ha hc),det_shift he⟩
    simp [hj']
  have hh' : d < if k+1=j then b else n m (k+1) := by
    split
    · next h => have := hle h;omega
    exact hd
  refine ⟨f k c+f (k+1) d,List.mem_flatMap.mpr ⟨k,List.mem_range'.mpr ⟨k-i,by omega,by omega⟩,
    List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨c,List.mem_range.mpr hc,
      List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨d,List.mem_range.mpr hh',rfl⟩))⟩))⟩,
    _,hf.add (F _ _ (by omega) hd (by omega)),
    sum_ne (H.order _ _ _ _ (by omega) (by omega) hc hd),he⟩

omit F in
theorem first_source (hl : 2 ≤ j) (hj : j < m.length) :
    let x := w (j-2) 0
    let y := w (j-1) (n m (j-1)-1)
    let z := w j 0
    det (x+z) (x+y)=0 ∨ det (x+z) y=0 ∨ det (x+z) (y+z)=0 := by
  have ht := H.three (j-2) (by omega)
  dsimp only at ht
  rw [show j-2+1=j-1 by omega,show j-2+2=j by omega] at ht
  exact ht

theorem first_complete (hl : 2 ≤ j) (hj : j < m.length) :
    LineFrom (firstLines m f j) (w (j-2) 0) (w j 0) := by
  have hp := H.pos (j-2) (by omega)
  have hq := H.pos (j-1) (by omega)
  have hx := F _ _ (by omega) hp (by omega)
  have hy := F (j-1) (n m (j-1)-1) (by omega) (by omega) (by omega)
  have hxy := H.order (j-2) 0 (j-1) (n m (j-1)-1) (by omega) (by omega) hp (by omega)
  rcases first_source H hl hj with h|h|h
  · exact ⟨_,List.mem_cons_self,_,hx.add hy,sum_ne hxy,h⟩
  · refine ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,_,hy,?_,h⟩
    intro h₀
    rw [h₀] at hxy
    simp [det] at hxy
  exact ⟨_,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
    _,hy.sub hx,diff_ne hxy,det_shift h⟩

end MixCert

end Directions.Critical
