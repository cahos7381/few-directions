module

public import Directions.Conic.WireBlend

/-!
# One of two interval tests succeeds for each pair of compatible edges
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
    {n m k r i j l u v w g b₀ s e N M K : ℕ}

open Sweep
variable {F G H D E : ℕ → ℝ} {α β γ δ u₁ u₂ : ℝ}

structure Wings (F G : ℕ → ℝ) (c : ℝ) : Prop where
  right : Wing F c
  left : Wing G c
  fused : F 1+G 1=c

theorem Wings.head (h : Wings F G α) : F 1≤α := by
  linarith only [h.fused,h.left.pos 1 (by decide)]

theorem Wings.mix (h : Wings F G α) (h' : Wings H D α) (hu : 0<δ) (hv : δ≤1) :
    Wings (blend F H δ) (blend G D δ) α :=
  ⟨h.right.mix h'.right hu hv,h.left.mix h'.left hu hv,
    by unfold blend;linear_combination (1-δ)*h.fused+δ*h'.fused⟩

inductive Shade where
  | slow
  | same
  | opposite
deriving Fintype, DecidableEq

/-- The view is oriented so that its first right gap is at least its
first left gap. A fast path is split by the direction of growth in x. -/
structure Graded (F G A B : ℕ → ℝ) (α : ℝ) (s : Shade) : Prop where
  own : Wings F G α
  other : Wings A B α
  bias : α≤2*F 1
  slow : s=.slow → α≤3
  fast : s≠.slow → 3≤α ∧ G 7≤1
  aligned : s=.same → B 7≤1
  reversed : s=.opposite → Thin A

variable {F' G' U₁ U₂ V₁ V₂ : ℕ → ℝ} {color : Shade}

theorem Graded.alternative
    (ha : Graded F G U₁ U₂ α color) (hb : Graded F' G' V₁ V₂ β color)
    (hu : 0<δ) (hv : δ≤1) (he : F'=blend V₁ H δ) :
    Fits (blend U₁ F δ) F' ∨ Fits (blend U₂ G δ) G' ∨ Fits H F := by
  have hm := ha.other.mix ha.own hu hv
  by_cases hs : color=.slow
  · exact .inl (hm.right.fit ((hm.right.short_reach (ha.slow hs) hm.head).trans
      (hb.own.right.reach_floor hb.bias)))
  obtain ⟨hα,hl⟩ := ha.fast hs
  obtain ⟨hβ,-⟩ := hb.fast hs
  rcases le_total α β with hj|hj
  · exact .inl (hm.right.fast_fit hb.own.right hβ hj hm.head hb.bias)
  have h₁ (hd : blend U₁ F δ 7≤1) := hm.right.fit (hm.right.compare hb.own.right hj hd)
  have h₂ (hd : blend U₂ G δ 7≤1) := hm.left.fit (hm.left.compare hb.own.left hj hd)
  cases color with
  | slow => exact (hs rfl).elim
  | same =>
    right;left
    apply h₂
    unfold blend
    linarith only [mul_le_mul_of_nonneg_left (ha.aligned rfl) (sub_nonneg.mpr hv),
      mul_le_mul_of_nonneg_left hl hu.le]
  | opposite =>
    rcases le_or_gt (blend U₁ F δ 7) 1 with hh|hh
    · exact .inl (h₁ hh)
    have hr := ha.own.right.force_ratio hα ha.own.head (ha.reversed rfl) hu hv hh
    exact .inr (.inr (ha.own.right.reverse_fit hα ha.bias hb.own.right hβ hj hb.bias
      hb.own.head hu hv hr (hb.reversed rfl) hb.other.right he))

end Wiring

end Directions
