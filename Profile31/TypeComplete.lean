/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.TypeMain
public import Profile31.Inactive.CGRank
public import Profile31.LevelGaps
public import Profile31.LCSecond

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace GrowthTypes

/-! Order classification for every fixed finite template away from the
baseline. Upper bounds work at every prescribed size, with two marked points.
The zero-excess congruence concerns unmarked baselines. -/

open Real
variable {d k n : ℕ} {q : Fin d → ℂ} {u : ℂ} {T : Finset Point} {p z : Point}

theorem fixed_template_orders (he : ∀ z∈T, z.2≠0) :
    (Rank.Cyclic T ∧ Rank.FiniteLaw T ∧ ∃! m, Rank.Period T m) ∨
    (¬Admissible T ∧ ¬Rank.Cyclic T ∧ ∃! d, Rank.PowerLaw T d) ∨
    (Admissible T ∧ (∃! rb : ℕ × Bool, Law T rb.1 rb.2) ∧
      ∀ p∈T, ∃ (d : ℕ) (q : Fin d → ℂ), Data T p q ∧
        ((Pure T p q ∧ Law T d true) ∨ (¬Pure T p q ∧ Law T (d+1) false))) := by
  rcases Rank.trichotomy he with ⟨ht,_⟩|h|h
  · refine Or.inr (Or.inr ⟨ht,unique_order ht,?_⟩)
    intro p hp
    obtain ⟨d,q,h⟩ := choose hp
    exact ⟨d,q,h,h.dichotomy ht⟩
  · exact Or.inl h
  exact Or.inr (Or.inl h)

theorem Data.at_anchor (h : Data T p q) (ht : Admissible T) :
    (Law T d true ↔ Pure T p q) ∧ (Law T (d+1) false ↔ ¬Pure T p q) := by
  refine ⟨⟨fun hl => ?_,h.pure_law ht⟩,⟨fun hu hs => ?_,h.extra ht⟩⟩
  · by_contra hs
    exact (by decide : true ≠ false) (hl.unique (h.extra ht hs)).2
  exact (by decide : true ≠ false) ((h.pure_law ht hs).unique hu).2

end GrowthTypes

end ComplexGap

end Directions.Critical
