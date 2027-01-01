/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Heights.FreeHeightRank

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Levels

namespace Free

open Real Fibres Label IntermediateField
variable {T : Finset Point} {p z w : Point} {A : Finset ℂ}
variable {d r k : ℕ} {q : Fin d → ℂ} {v : Fin r → ℂ}

open GrowthTypes
variable {b : Bool} {s t : ℕ} {C : ℝ} {u : ℕ → ℕ}

theorem height_zero (he : ∀ z∈T,z.2≠0) (hh : (heights T).card≤d+1) (hd : 1≤d)
    (hn : ¬(Admissible T ∧ Law T d true)) : limitAt T d 0 := by
  by_cases ht : Admissible T
  · obtain ⟨⟨s,b⟩,hl,_⟩ := unique_order ht
    change Law T s b at hl
    have hr := rank_bound ht hh hl
    by_cases hs : s<d
    · exact strict_decay hl hs
    obtain rfl : s=d := by omega
    cases b
    · exact uncorrected hl
    exact (hn ⟨ht,hl⟩).elim
  exact inactive he ht hd


/-- A simultaneous bound on the number of points and the number of heights.
The latter determines the largest scale, the former the range of coefficients. -/
theorem height_spectrum (he : ∀ z∈T,z.2≠0) (hc : T.card=s+1) (hs : 1≤s)
    (hh : (heights T).card≤d+1) (hd : 1≤d) :
    ∃! r : ℕ, r<s ∧ limitAt T d r := by
  by_cases ht : Admissible T ∧ Law T d true
  · obtain ⟨p,z,q,h⟩ := (at_top_order ht.1 hh ht.2).2
    have hu : limitAt T d (rank T p z q) := h.limit (Strip.not_flat ht.1)
    exact ⟨_,⟨lt_of_le_of_lt (rank_le h.toBase hc q) (by omega),hu⟩,
      fun i hi => hi.2.unique hd hu⟩
  have hu := height_zero he hh hd ht
  exact ⟨0,⟨hs,hu⟩,fun _ hi => hi.2.unique hd hu⟩

theorem height_positive_iff (he : ∀ z∈T,z.2≠0) (hh : (heights T).card≤d+1) (hd : 1≤d) (hr : 0<r) :
    limitAt T d r ↔ ¬Flat T ∧ (heights T).card=d+1 ∧
      ∃ (p z : Point) (q : Fin d → ℂ), Full T p z q ∧ rank T p z q = r := by
  constructor
  · intro hl
    have ht : Admissible T ∧ Law T d true := by
      by_contra h
      exact hr.ne' (hl.unique hd (height_zero he hh hd h))
    obtain ⟨p,z,q,h⟩ := (at_top_order ht.1 hh ht.2).2
    have hn := Strip.not_flat ht.1
    exact ⟨hn,(at_top_order ht.1 hh ht.2).1,p,z,q,h,(hl.unique hd (h.limit hn)).symm⟩
  rintro ⟨hn,_,p,z,q,h,rfl⟩
  exact h.limit hn

theorem height_zero_iff (he : ∀ z∈T,z.2≠0) (hh : (heights T).card≤d+1) (hd : 1≤d) :
    limitAt T d 0 ↔ ¬(Admissible T ∧ Law T d true) := by
  refine ⟨?_,height_zero he hh hd⟩
  rintro hu ⟨ht,hl⟩
  obtain ⟨p,z,q,h⟩ := (at_top_order ht hh hl).2
  have hn := Strip.not_flat ht
  exact (h.positive hn).ne (hu.unique hd (h.limit hn))




end Free

end Levels

end ComplexGap

end Directions.Critical
