/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Graph.CriticalMixedGraph

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! The normalized pair and the first point on the third spoke. -/

open IndexedSpokes.RatWindow

namespace MixCert

variable {m : List ℕ} {w : ℕ → ℕ → ℂ} {f : ℕ → ℕ → V} {full : Bool}
  {i a j b k c d : ℕ} {x y z u v : ℂ} {p q : V}

def start (lam : ℤ) (i a : ℕ) : V :=
  if i=0 then if a=0 then ⟨1,0,1⟩ else ⟨lam,0,1⟩ else ⟨0,1,1⟩

def firstStep (lam : ℤ) (p : V) := finish [2,1,1] (start lam) p

theorem start_fits (H : MixedWindow m w false) (h₀ : 2 ≤ n m 0)
    {lam : ℤ} (hl : (w 0 1).re=lam) : Fits [2,1] w (start lam) := by
  intro i a hi ha
  simp only [List.length_cons,List.length_nil] at hi
  rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
  · have he : a < 2 := ha
    rcases (show a=0 ∨ a=1 by omega) with rfl|rfl
    · rw [H.first];constructor <;> norm_num [start]
    have hh := H.horizontal 1 h₀
    constructor <;> simp [start,hl,hh]
  have he : a < 1 := ha
  rw [show a=0 by omega,H.second]
  constructor <;> simp [start]

theorem first_prefix (H : MixedWindow m w false) (h₀ : 2 ≤ n m 0)
    (h₁ : n m 1=1) (hl : 3 ≤ m.length) :
    MixedPrefix [2,1,1] m := by
  refine ⟨by decide,hl,?_,?_,?_⟩
  · intro i hi
    simp only [List.length_cons,List.length_nil] at hi
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;> decide
  · intro i hi
    simp only [List.length_cons,List.length_nil] at hi
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
    · exact h₀
    · exact h₁.ge
    exact H.pos _ hl
  intro i hi hh
  simp only [List.length_cons,List.length_nil] at hh
  rw [show i=1 by omega]
  exact h₁.symm

theorem has_third (H : MixedWindow m w false) (h₀ : n m 0 ≤ 4) (h₁ : n m 1=1)
    (hw : 7 ≤ m.sum) : 3 ≤ m.length := by
  have hs := H.two
  by_contra! hn
  have hh : m=[n m 0,n m 1] := by
    apply List.ext_getElem (by simp;omega)
    intro i hi _
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
    · simp [n,List.getElem?_eq_getElem hi]
    simp [n,List.getElem?_eq_getElem hi]
  have he := congrArg List.sum hh
  simp only [List.sum_cons,List.sum_nil] at he
  omega

theorem first_sound (H : MixedWindow m w false) (h₀ : 2 ≤ n m 0)
    (h₁ : n m 1=1) (hl : 3 ≤ m.length) {lam : ℤ} (hx : (w 0 1).re=lam)
    {good : List V} (hc : check [2,1,1] (start lam) false good (.use .pair []) = true) :
    ∃ p ∈ good, Fits [2,1,1] w (firstStep lam p) :=
  check_sound (H.sub _ (first_prefix H h₀ h₁ hl))
    (grow_fit (start_fits H h₀ hx) true) hc

end MixCert

end Directions.Critical
