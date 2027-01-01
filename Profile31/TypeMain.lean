/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Specialization.CGAmoeba
public import Profile31.Types.TypeUnique
public import Profile31.Torus.ExpandPlus

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace GrowthTypes

/-! The complete logarithmic classification at a fixed active template.
The dichotomy does not depend on the chosen anchor or transcendence basis. -/

open Real
variable {d k n : ℕ} {q : Fin d → ℂ} {u : ℂ} {T : Finset Point} {p z : Point}

theorem Data.extra (h : Data T p q) (ht : Admissible T) (hs : ¬Pure T p q) :
    Law T (d+1) false := by
  unfold Pure at hs
  push Not at hs
  obtain ⟨z,hz,hn⟩ := hs
  obtain ⟨P,hP⟩ := principal_exists h.independent (h.spanning z hz)
  have hm := ratio_mem_heightGroup h.anchor hz
  apply h.mixed_law ht
  rcases hP.branch (h.nonzero ht) (MixedRank.nonzero ht.external hm) with
    ⟨a,ha,b,hb⟩|⟨a,ha,b,η,hη,hb⟩
  · exact h.number ht hm hn a ha b hb
  exact h.branch ht hm a ha b η hη hb

theorem Data.dichotomy (h : Data T p q) (ht : Admissible T) :
    (Pure T p q ∧ Law T d true) ∨ (¬Pure T p q ∧ Law T (d+1) false) := by
  by_cases hs : Pure T p q
  · exact Or.inl ⟨hs,h.pure_law ht hs⟩
  exact Or.inr ⟨hs,h.extra ht hs⟩

theorem Data.intrinsic {r : ℕ} {g : Fin r → ℂ}
    (h : Data T p q) (h' : Data T z g) (ht : Admissible T) :
    d=r ∧ (Pure T p q ↔ Pure T z g) := by
  rcases h.dichotomy ht with ⟨ha,hl⟩|⟨ha,hl⟩ <;>
    rcases h'.dichotomy ht with ⟨hb,hu⟩|⟨hb,hu⟩ <;>
    obtain ⟨h₁,h₂⟩ := hl.unique hu
  · exact ⟨h₁,iff_of_true ha hb⟩
  · contradiction
  · contradiction
  exact ⟨Nat.succ.inj h₁,iff_of_false ha hb⟩

theorem classification (ht : Admissible T) :
    ∃ (d : ℕ) (q : Fin d → ℂ) (p : Point), Data T p q ∧
      ((Pure T p q ∧ Law T d true) ∨ (¬Pure T p q ∧ Law T (d+1) false)) := by
  obtain ⟨p,hp,_⟩ := ht.ratio
  obtain ⟨d,q,h⟩ := choose hp
  exact ⟨d,q,p,h,h.dichotomy ht⟩

theorem unique_order (ht : Admissible T) : ∃! rb : ℕ × Bool, Law T rb.1 rb.2 := by
  obtain ⟨d,q,p,h,hh⟩ := classification ht
  have unique (r : ℕ) (b : Bool) (hr : Law T r b) : ∃! rb : ℕ × Bool, Law T rb.1 rb.2 := by
    refine ⟨(r,b),hr,?_⟩
    rintro ⟨s,t⟩ hs
    exact Prod.ext (Law.unique hs hr).1 (Law.unique hs hr).2
  rcases hh with ⟨_,hl⟩|⟨_,hl⟩ <;> exact unique _ _ hl

end GrowthTypes

end ComplexGap

end Directions.Critical
