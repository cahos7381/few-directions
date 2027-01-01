/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Graph.CriticalMixedShape

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Every active prefix can be continued or is already the complete window. -/

open IndexedSpokes.RatWindow

namespace MixCert

variable {m : List ℕ} {w : ℕ → ℕ → ℂ} {f : ℕ → ℕ → V} {full : Bool}
  {i a j b k c d : ℕ} {x y z u v : ℂ} {p q : V}

variable {r : List ℕ} {fresh : Bool}

structure Active (r m : List ℕ) : Prop extends MixedPrefix r m where
  start : n r 0 = n m 0

theorem Active.initial (H : MixedWindow m w false) (h₀ : n m 0=2) (h₁ : n m 1=1) :
    Active [2,1] m := by
  refine ⟨⟨by decide,H.two,?_,?_,?_⟩,h₀.symm⟩
  · intro i hi
    have : i=0 ∨ i=1 := by simp only [List.length_cons,List.length_nil] at hi;omega
    rcases this with rfl|rfl <;> decide
  · intro i hi
    have : i=0 ∨ i=1 := by simp only [List.length_cons,List.length_nil] at hi;omega
    rcases this with rfl|rfl
    · exact h₀.ge
    exact h₁.ge
  intro i hi hh
  simp only [List.length_cons,List.length_nil] at hh
  omega

theorem Active.prior (h : Active r m) (hi : i+1 < r.length) : n r i=n m i := by
  by_cases hz : i=0
  · exact hz ▸ h.start
  exact h.same i (by omega) hi

theorem Active.extend (H : MixedWindow m w full) (h : Active r m) (hne : r≠m) :
    ∃ fresh : Bool, Active (grow r fresh) m := by
  have hs := h.two
  have hl := h.length
  have h₀ := h.pos (r.length-1) (by omega)
  have h₁ := h.le (r.length-1) (by omega)
  rcases h₁.eq_or_lt with he|he
  · have hlt : r.length < m.length := by
      by_contra! hn
      apply hne
      apply List.ext_getElem (by omega)
      intro i hi hj
      have hh : n r i=n m i := by
        rcases lt_or_eq_of_le (show i ≤ r.length-1 by omega) with hi|rfl
        · exact h.prior (by omega)
        exact he
      rwa [n,n,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj] at hh
    have hg : (grow r true).length = r.length+1 := by rw [grow_length];rfl
    have early (i : ℕ) (hi : i < r.length) : n (grow r true) i = n m i := by
      rw [(grow_early (m:=r) (fresh:=true) (i:=i) (by omega)).2]
      rcases lt_or_eq_of_le (show i ≤ r.length-1 by omega) with hi|rfl
      · exact h.prior (by omega)
      exact he
    refine ⟨true,⟨by omega,by omega,?_,?_,?_⟩,early 0 (by omega)⟩
    · intro i hi
      rcases lt_or_eq_of_le (show i ≤ r.length by omega) with hi|rfl
      · rw [early _ hi];exact H.pos _ (by omega)
      have hh := grow_last r true
      rw [hg,Nat.add_sub_cancel] at hh
      simp [hh]
    · intro i hi
      rcases lt_or_eq_of_le (show i ≤ r.length by omega) with hi|rfl
      · exact (early _ hi).le
      have hh := grow_last r true
      rw [hg,Nat.add_sub_cancel] at hh
      rw [hh]
      exact H.pos _ hlt
    intro i _ hi
    exact early _ (by omega)
  have hg : (grow r false).length = r.length := by simp [grow_length];omega
  have early (i : ℕ) (hi : i+1 < r.length) : n (grow r false) i = n m i :=
    (grow_early (m:=r) (fresh:=false) (i:=i) (by omega)).2.trans (h.prior hi)
  have last := grow_last r false
  rw [hg] at last
  simp only [Bool.false_eq_true,ite_false] at last
  refine ⟨false,⟨by omega,by omega,?_,?_,?_⟩,early 0 (by omega)⟩
  · intro i hi
    rcases lt_or_eq_of_le (show i ≤ r.length-1 by omega) with hi|rfl
    · rw [early _ (by omega)];exact H.pos _ (by omega)
    rw [last]
    omega
  · intro i hi
    rcases lt_or_eq_of_le (show i ≤ r.length-1 by omega) with hi|rfl
    · exact (early _ (by omega)).le
    rw [last]
    exact he
  intro i _ hi
  exact early _ (by omega)

theorem Active.finish (H : MixedWindow m w full) (h : Active r m) (he : m.sum ≤ r.sum) :
    r = m :=
  (list_strict H.pos h.length h.le).resolve_right he.not_gt

theorem Active.only_new (h : Active (grow [2,1] fresh) m) (h₁ : n m 1=1) : fresh=true := by
  cases fresh with
  | true => rfl
  | false =>
    have hh : 2 ≤ n m 1 := h.le 1 (by decide)
    omega

end MixCert

end Directions.Critical
