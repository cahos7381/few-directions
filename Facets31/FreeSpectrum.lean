/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Independent.FreeClass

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
variable {b : Bool} {s : ℕ} {C : ℝ} {u : ℕ → ℕ}

theorem cost_injective (hd : 0<d) : Function.Injective (cost d) := by
  intro i j he
  rw [cost,cost,div_left_inj₀ (by positivity),mul_left_inj' (by positivity)] at he
  exact_mod_cast he

theorem limitAt.unique (hd : 0<d) (h : limitAt T d r) (h' : limitAt T d s) : r=s :=
  cost_injective hd (tendsto_nhds_unique (h (fun _ => false)) (h' (fun _ => false)))

/-- Every fixed set of d+1 off-line points has one of d possible leading coefficients
at the largest growth rate for that number of points. -/
theorem spectrum (he : ∀ z∈T,z.2≠0) (hc : T.card=d+1) (hd : 1≤d) :
    ∃! r : ℕ, r<d ∧ limitAt T d r := by
  by_cases ht : Admissible T ∧ Law T d true
  · obtain ⟨p,z,q,h⟩ := full_of_top_order ht.1 hc ht.2
    have hu : limitAt T d (rank T p z q) := h.limit (Strip.not_flat ht.1)
    exact ⟨_,⟨lt_of_le_of_lt (rank_le h.toBase hc q) (by omega),hu⟩,
      fun i hi => hi.2.unique hd hu⟩
  have hu := other_zero he hc hd ht
  exact ⟨0,⟨hd,hu⟩,fun _ hi => hi.2.unique hd hu⟩

theorem positive_iff (he : ∀ z∈T,z.2≠0) (hc : T.card=d+1) (hd : 1≤d) (hr : 0<r) :
    limitAt T d r ↔ ¬Flat T ∧
      ∃ (p z : Point) (q : Fin d → ℂ), Full T p z q ∧ rank T p z q = r := by
  constructor
  · intro hl
    have ht : Admissible T ∧ Law T d true := by
      by_contra h
      exact hr.ne' (hl.unique hd (other_zero he hc hd h))
    obtain ⟨p,z,q,h⟩ := full_of_top_order ht.1 hc ht.2
    have hn := Strip.not_flat ht.1
    exact ⟨hn,p,z,q,h,(hl.unique hd (h.limit hn)).symm⟩
  rintro ⟨hn,p,z,q,h,rfl⟩
  exact h.limit hn

theorem zero_iff (he : ∀ z∈T,z.2≠0) (hc : T.card=d+1) (hd : 1≤d) :
    limitAt T d 0 ↔ ¬(Admissible T ∧ Law T d true) := by
  refine ⟨?_,other_zero he hc hd⟩
  rintro hu ⟨ht,hl⟩
  obtain ⟨p,z,q,h⟩ := full_of_top_order ht hc hl
  have hn := Strip.not_flat ht
  exact (h.positive hn).ne (hu.unique hd (h.limit hn))


end Free

end Levels

end ComplexGap

end Directions.Critical
