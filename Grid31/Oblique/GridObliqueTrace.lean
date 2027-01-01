/-
Few Directions Project. Apache-2.0.
-/
module

public import Grid31.Oblique.GridObliqueExtract

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Grid

/-! The exact trace of an oblique extremizer. The second coordinate uses
all the negative parameters and misses only the two largest positive ones. -/

namespace Oblique

variable {N : ℕ} {d t : ℤ}

def slots (N : ℕ) : Finset ℤ :=
  ((range (count N-2)).image positive) ∪
    ((range (count N)).image (fun j => 1-positive j))

theorem slots_card (hn : 10000 ≤ N) : (slots N).card = 2*count N-2 := by
  have hd : Disjoint ((range (count N-2)).image positive)
      ((range (count N)).image (fun j => 1-positive j)) := by
    rw [disjoint_left]
    intro t h h'
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    obtain ⟨j,_,he⟩ := mem_image.mp h'
    have := positive_ge i
    have := positive_ge j
    omega
  have hi : Function.Injective (fun j => 1-positive j) :=
    fun _ _ he => positive_mono.injective (by simpa using he)
  rw [slots,card_union_of_disjoint hd,card_image_of_injective _ positive_mono.injective,
    card_image_of_injective _ hi,card_range,card_range]
  have := count_near hn
  omega

theorem slots_valid (hn : 10000 ≤ N) (hd : Placement N 0 d)
    (ht : t ∈ slots N) :
    t ∈ parameters N d ∧ t+3 ∈ parameters N d := by
  have hc := count_near hn
  have ok (j : ℕ) (hj : j < count N) : positive j ∈ parameters N d :=
    param_pair (hd.initial.mpr (by omega))
  rcases mem_union.mp ht with h|h
  · obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    have := mem_range.mp hj
    rw [← positive_two]
    exact ⟨ok _ (by omega),ok _ (by omega)⟩
  obtain ⟨j,hj,rfl⟩ := mem_image.mp h
  have := mem_range.mp hj
  refine ⟨mirror (ok j this),?_⟩
  match j with
  | 0 =>
    rw [show 1-positive 0+3 = positive 1 by decide]
    exact ok _ (by omega)
  | 1 =>
    rw [show 1-positive 1+3 = positive 0 by decide]
    exact ok _ (by omega)
  | j+2 =>
    rw [positive_two,show 1-(positive j+3)+3 = 1-positive j by omega]
    exact mirror (ok _ (by omega))

namespace Copy

variable (p : Copy N)

def point (t : ℤ) : ℤ × ℤ :=
  (flip N p.rx (p.x0+height (t+3)/6),flip N p.ry (p.y0+height t/6))

def trace : Points := (slots N).image p.point

theorem coords (hn : 10000 ≤ N) (ht : t ∈ slots N) :
    (0 ≤ (p.point t).1 ∧ (p.point t).1 ≤ (N:ℤ) ∧
      0 ≤ (p.point t).2 ∧ (p.point t).2 ≤ (N:ℤ)) ∧
    6*p.x (p.point t) = height (t+3) ∧ 6*p.y (p.point t) = height t := by
  obtain ⟨x,hx,hx',hxe⟩ := mem_parameters.mp (slots_valid hn p.firstX ht).2
  obtain ⟨y,hy,hy',hye⟩ := mem_parameters.mp (slots_valid hn p.firstY ht).1
  have h₁ : p.x0+height (t+3)/6 = x := by omega
  have h₂ : p.y0+height t/6 = y := by omega
  simp only [Copy.x,Copy.y,point,h₁,h₂,flip_twice,hxe,hye,and_true]
  have hh := flip_bounds ⟨hx,hx'⟩ p.rx
  exact ⟨hh.1,hh.2,flip_bounds ⟨hy,hy'⟩ p.ry⟩

theorem recover (hn : 10000 ≤ N) (ht : t ∈ slots N) :
    p.x (p.point t)-p.y (p.point t) = t+1 ∧ p.Fits (p.point t) := by
  obtain ⟨_,hx,hy⟩ := p.coords hn ht
  exact relation hx hy (by omega)

theorem trace_card (hn : 10000 ≤ N) : p.trace.card = 2*count N-2 := by
  have hi : Set.InjOn p.point ↑(slots N) := by
    intro s hs t ht he
    have h := (p.recover hn hs).1
    rw [he,(p.recover hn ht).1] at h
    omega
  rw [trace,card_image_of_injOn hi,slots_card hn]

theorem trace_inside (hn : 10000 ≤ N) : Inside N p.trace := by
  intro i hi
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hi
  exact (p.coords hn ht).1

theorem trace_fits (hn : 10000 ≤ N) : ∀ i ∈ p.trace, p.Fits i := by
  intro i hi
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hi
  exact (p.recover hn ht).2

end Copy

end Oblique

end Directions.Grid
