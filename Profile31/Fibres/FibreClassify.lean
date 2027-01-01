/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Fibres.FibreObstruction
public import Profile31.Algebraic.CGAlgebraic

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Fibres

/-! The order of the extremal direction count detects algebraicity
of the height ratios, with one exception for collinear off-line points. -/

open Real

variable {T : Finset Point}

def AlgebraicHeights (T : Finset Point) : Prop :=
  ∀ z∈T, ∀ w∈T, IsAlgebraic ℚ (z.2/w.2)

def Flat (T : Finset Point) : Prop :=
  ∀ p∈T, ∀ z∈T, ∀ w∈T, determinant p z w = 0

theorem alternatives (he : ∀ z∈T,z.2≠0) :
    Transverse T ↔ ¬Flat T ∧ ¬AlgebraicHeights T := by
  constructor
  · rintro ⟨_,⟨p,hp,z,hz,hi⟩,⟨a,ha,b,hb,c,hc,hd⟩⟩
    exact ⟨fun h => hd (h _ ha _ hb _ hc),fun h => hi (h _ hp _ hz)⟩
  rintro ⟨ht,hr⟩
  unfold Flat at ht
  unfold AlgebraicHeights at hr
  push Not at ht hr
  exact ⟨he,hr,ht⟩

theorem affordable_iff (he : ∀ z∈T,z.2≠0) :
    Affordable T ↔ Flat T ∨ AlgebraicHeights T := by
  constructor
  · intro h
    by_contra! hn
    exact not_affordable ((alternatives he).mpr hn) h
  rintro (ht|ha)
  · apply cheap_inactive he
    intro ht'
    obtain ⟨p,hp,z,hz,w,hw,hd⟩ := ht'.triangle
    exact hd (ht _ hp _ hz _ hw)
  exact algebraic_template he ha

theorem recurring_iff (he : ∀ z∈T,z.2≠0) :
    (∃ C : ℝ, 0<C ∧ ∃ᶠ k : ℕ in atTop, ∃ A : Finset ℂ, A.card=k ∧
      (excess A T:ℝ)*(1+log (1+(k:ℝ))) ≤ C*k) ↔ Flat T ∨ AlgebraicHeights T := by
  constructor
  · rintro ⟨C,_,hc⟩
    by_contra! hn
    obtain ⟨k,⟨A,ha,hu⟩,hl⟩ := (hc.and_eventually (expensive ((alternatives he).mpr hn) C)).exists
    exact (hl A ha).not_ge hu
  intro h
  obtain ⟨C,hC,h⟩ := (affordable_iff he).mpr h
  refine ⟨C,hC,Eventually.frequently ?_⟩
  filter_upwards [eventually_ge_atTop 2] with k hk
  obtain ⟨A,_,_,ha,hu⟩ := h k hk
  exact ⟨A,ha,hu⟩

theorem active_iff (ht : Admissible T) : Affordable T ↔ AlgebraicHeights T := by
  obtain ⟨p,hp,z,hz,w,hw,hd⟩ := ht.triangle
  rw [affordable_iff ht.external,or_iff_right (show ¬Flat T from fun h => hd (h _ hp _ hz _ hw))]

end Fibres

end ComplexGap

end Directions.Critical
