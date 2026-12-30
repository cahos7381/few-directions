module

public import Addenda.Configurations.SevenZone

/-!
# Exact counting with the two smaller orders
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
namespace Seven

open Atoms Frequency

variable {φ : Mark → ℂ} {K : ℕ} {i j : Mark} {S T : Finset Mark}


theorem cover (g : Grid O A u h) :
    remainder A u = (family A (code u) first narrow ∪ family A (code u) second narrow) ∪
      (remainder (zone A (code u) 60) u ∪ remainder (zone A (code u) 42) u) := by
  ext X
  simp only [mem_union]
  constructor
  · intro hx
    have q := g.scene hx
    rw [inside hx,inside hx]
    by_cases h₁ : small X (code u) 60
    · exact Or.inr (Or.inl h₁)
    by_cases h₂ : small X (code u) 42
    · exact Or.inr (Or.inr h₂)
    left
    rcases classify q with h|h|⟨a,ha,he⟩|⟨a,ha,he⟩
    · exact (h₂ h).elim
    · exact (h₁ h).elim
    · have ht : narrow.test a (code u) :=
        ⟨fun hb => h₁ (by rw [he];exact small_first (by decide) hb g.code_nz),
         fun hb => h₂ (by rw [he];exact small_first (by decide) hb g.code_nz)⟩
      exact Or.inl (mem_family.mpr ⟨a,mem_seeds.mpr ⟨q.subset ha,ht,he ▸ q.subset⟩,he.symm⟩)
    have ht : narrow.test a (code u) :=
      ⟨fun hb => h₁ (by rw [he];exact small_second (by decide) hb g.code_nz (q.nz ha)),
       fun hb => h₂ (by rw [he];exact small_second (by decide) hb g.code_nz (q.nz ha))⟩
    exact Or.inr (mem_family.mpr ⟨a,mem_seeds.mpr ⟨q.subset ha,ht,he ▸ q.subset⟩,he.symm⟩)
  rintro ((h|h)|(h|h))
  · obtain ⟨a,ha,rfl⟩ := mem_family.mp h
    exact (g.one ha).1.mem
  · obtain ⟨a,ha,rfl⟩ := mem_family.mp h
    exact (g.two ha).1.mem
  all_goals
    obtain ⟨hs,ht⟩ := mem_rem.mp h
    exact mem_rem.mpr ⟨hs.trans (filter_subset ..),ht⟩

theorem outside (A : Finset ℂ) (u : ℂ) :
    Disjoint (family A (code u) first narrow ∪ family A (code u) second narrow)
      (remainder (zone A (code u) 60) u ∪ remainder (zone A (code u) 42) u) := by
  apply disjoint_left.mpr
  intro X hx hy
  have hm : ∃ a ∈ X, narrow.test a (code u) := by
    rcases mem_union.mp hx with hx|hx
    · obtain ⟨a,ha,rfl⟩ := mem_family.mp hx
      exact ⟨a,mem_insert_of_mem (mem_insert_self ..),(mem_seeds.mp ha).2.1⟩
    obtain ⟨a,ha,rfl⟩ := mem_family.mp hx
    exact ⟨a,mem_insert_self ..,(mem_seeds.mp ha).2.1⟩
  obtain ⟨a,ha,h₁,h₂⟩ := hm
  rcases mem_union.mp hy with h|h
  · exact h₁ (mem_filter.mp ((mem_rem.mp h).1 ha)).2
  exact h₂ (mem_filter.mp ((mem_rem.mp h).1 ha)).2

theorem formula (g : Grid O A u h) :
    3*(remainder A u).card + 3*(remainder (zone A (code u) 6) u).card =
    (seeds A (code u) first narrow).card + 3*(seeds A (code u) second narrow).card +
      3*(remainder (zone A (code u) 60) u).card + 3*(remainder (zone A (code u) 42) u).card := by
  have hc := card_union_add_card_inter (remainder (zone A (code u) 60) u)
    (remainder (zone A (code u) 42) u)
  rw [meet,overlap A g.code_nz] at hc
  rw [cover g,card_union_of_disjoint (outside A u),card_union_of_disjoint (g.apart narrow),
    g.first_count narrow,g.second_count narrow]
  omega

end Seven
end Triple

end Trace

end Directions
