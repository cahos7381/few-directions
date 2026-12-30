module

public import Addenda.Incidence.TripleMultiplicity

/-!
# Exact reduction to two linear counts and a bounded exceptional set
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners
open scoped Classical

variable {O A B U X Y : Finset ℂ} {E : Finset (Finset ℂ)} {k m n : ℕ} {z : ℂ}

variable {u v w x y a b c d : ℂ} {l : ℝ} {s t : ℂ × ℂ} {h : ℕ}

open Trim LinearBound
variable {p r : ℂ}

namespace Triple

open Atoms Frequency

variable {K : ℕ} {i j : Mark} {S T : Finset Mark}

namespace Grid

variable (g : Grid O A u h)
include g

theorem cover :
    remainder A u = family A (code u) first ∪ family A (code u) second ∪
      remainder (window A (code u)) u := by
  ext X
  simp only [mem_union]
  constructor
  · intro hx
    have q := g.scene hx
    by_cases h₁ : small X (code u) 420
    · obtain ⟨hs,ht⟩ := mem_rem.mp hx
      exact Or.inr (mem_rem.mpr ⟨fun x hm => mem_filter.mpr ⟨hs hm,h₁ _ hm⟩,ht⟩)
    left
    rcases q.classify with h|h|⟨a,ha,he⟩|⟨a,ha,he⟩
    · exact (h₁ (h.raise (by decide))).elim
    · exact (h₁ (h.raise (by decide))).elim
    · exact Or.inl (mem_family.mpr ⟨a,mem_seeds.mpr ⟨q.subset ha,fun hb =>
        h₁ (by rw [he];exact small_first (by decide) hb g.code_nz),he ▸ q.subset⟩,he.symm⟩)
    exact Or.inr (mem_family.mpr ⟨a,mem_seeds.mpr ⟨q.subset ha,fun hb =>
      h₁ (by rw [he];exact small_second (by decide) hb g.code_nz (q.nz ha)),he ▸ q.subset⟩,he.symm⟩)
  rintro ((h|h)|h)
  · obtain ⟨a,ha,rfl⟩ := mem_family.mp h
    exact (g.one ha).1.mem
  · obtain ⟨a,ha,rfl⟩ := mem_family.mp h
    exact (g.two ha).1.mem
  obtain ⟨hs,ht⟩ := mem_rem.mp h
  exact mem_rem.mpr ⟨hs.trans (filter_subset ..),ht⟩

omit g in
theorem outside (A : Finset ℂ) (u : ℂ) :
    Disjoint (family A (code u) first ∪ family A (code u) second)
      (remainder (window A (code u)) u) := by
  apply disjoint_left.mpr
  intro X hx hy
  have hs := (mem_rem.mp hy).1
  rcases mem_union.mp hx with hx|hx
  · obtain ⟨a,ha,rfl⟩ := mem_family.mp hx
    exact (mem_seeds.mp ha).2.1 (mem_filter.mp (hs (mem_insert_of_mem (mem_insert_self ..)))).2
  obtain ⟨a,ha,rfl⟩ := mem_family.mp hx
  exact (mem_seeds.mp ha).2.1 (mem_filter.mp (hs (mem_insert_self ..))).2

theorem formula :
    3*(remainder A u).card = (seeds A (code u) first).card +
      3*(seeds A (code u) second).card + 3*(remainder (window A (code u)) u).card := by
  rw [g.cover,card_union_of_disjoint (outside A u),card_union_of_disjoint (g.apart broad),
    g.first_count broad,g.second_count broad]
  ring

theorem rest :
    (window A (code u)).card ≤ 840 ∧ (remainder (window A (code u)) u).card ≤ 588000 := by
  have n := window_cap g.pair.zero (code u)
  have hs : window A (code u) ⊆ A := filter_subset ..
  have q := g.pair
  have w : Pair O (window A (code u)) u (-u) :=
    ⟨q.gen,hs.trans q.sub,fun _ h => q.unit _ (hs h),q.left,q.right,q.diff,q.first,q.second⟩
  have ht := w.quads g.pos (hs.trans g.sub)
  have hl : (remainder (window A (code u)) u).card ≤ (quadruples (window A (code u)) u (-u)).card :=
    card_filter_le ..
  exact ⟨n,by have := Nat.pow_le_pow_left n 2;omega⟩

end Grid

end Triple

end Trace

end Directions
