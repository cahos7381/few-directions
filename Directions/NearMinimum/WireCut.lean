module

public import Directions.NearMinimum.TriangleFloor

/-!
# Ordering parallel classes and taking a cut between consecutive slopes
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Wiring

open scoped Classical
open Grid Corners Views Views.Spread Observers
variable {P A B V X Y : Finset ℂ} {S : Finset ℝ} {x y z t p q a b c d : ℂ}
    {n m k r i j l u v w h g b₀ s e N M K : ℕ}

structure Regular (P : Finset ℂ) : Prop where
  gen : General P
  sep : Set.InjOn Complex.re ↑P

theorem separating_real (L H : Finset ℝ) (h : ∀ x∈L, ∀ y∈H, x<y) :
    ∃ r : ℝ, (∀ x∈L, x<r) ∧ (∀ y∈H, r<y) := by
  rcases L.eq_empty_or_nonempty with rfl|hl
  · rcases H.eq_empty_or_nonempty with rfl|hh
    · exact ⟨0,by simp⟩
    exact ⟨H.min' hh-1,by simp,fun y hy =>
      (sub_lt_self _ (by norm_num : (0:ℝ)<1)).trans_le (min'_le H y hy)⟩
  rcases H.eq_empty_or_nonempty with rfl|hh
  · exact ⟨L.max' hl+1,fun x hx =>
      (le_max' L x hx).trans_lt (lt_add_one _),by simp⟩
  obtain ⟨u,hu,hu'⟩ := exists_between (h _ (max'_mem L hl) _ (min'_mem H hh))
  exact ⟨u,fun x hx => (le_max' L x hx).trans_lt hu,fun y hy => hu'.trans_le (min'_le H y hy)⟩

theorem cut (S : Finset ℝ) (i : ℕ) :
    ∃ r : ℝ, ∀ x∈S, (rank S x < i ↔ x<r) ∧ (i≤rank S x ↔ r<x) := by
  obtain ⟨r,hl,hr⟩ := separating_real (S.filter (fun x => rank S x < i))
    (S.filter (fun x => i≤rank S x)) (by
      intro x hx y hy
      by_contra! he
      exact (mem_filter.mp hx).2.not_ge ((mem_filter.mp hy).2.trans (rank_mono S he)))
  refine ⟨r,fun x hx => ?_⟩
  rcases lt_or_ge (rank S x) i with he|he
  · have hh := hl x (mem_filter.mpr ⟨hx,he⟩)
    exact ⟨iff_of_true he hh,iff_of_false he.not_ge hh.not_gt⟩
  have hh := hr x (mem_filter.mpr ⟨hx,he⟩)
  exact ⟨iff_of_false he.not_gt hh.not_gt,iff_of_true he hh⟩

def tick (P : Finset ℂ) (x y : ℂ) := rank (slopeSet P) (slope x y)

theorem tick_symm (P : Finset ℂ) (x y : ℂ) : tick P x y=tick P y x := by
  rw [tick,slope_symm,tick]

def precedes (P : Finset ℂ) (i : ℕ) (x y : ℂ) :=
  x.re < y.re ∧ i≤tick P x y ∨ y.re < x.re ∧ tick P x y < i

def lower (P : Finset ℂ) (i : ℕ) (x : ℂ) := P.filter fun y => precedes P i y x

def place (P : Finset ℂ) (i : ℕ) (x : ℂ) : ℤ := (lower P i x).card

theorem precedes_irrefl (P : Finset ℂ) (i : ℕ) (x : ℂ) : ¬precedes P i x x := by
  simp [precedes]

end Wiring

end Directions
