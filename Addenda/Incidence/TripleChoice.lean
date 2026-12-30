module

public import Addenda.Incidence.TripleSmall

/-!
# An equilateral triple on one side of a transversal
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

variable {K : ℕ} {i j : Mark} {S T : Finset Mark} {f g : ℂ}

theorem majority {d : ℂ → ℂ} (hi : Y.card = 3)
    (ht : transversal Y p r d) (hm : moment Y p r = 0) :
    ∃ g : ℂ → ℂ, transversal Y p r g ∧ 2 ≤ (Y.filter fun y => g y = p*y).card := by
  by_cases hc : 2 ≤ (Y.filter fun y => d y = p*y).card
  · exact ⟨d,ht,hc⟩
  let g := fun x => mass p r x - d x
  have hg (x) (hx : x ∈ Y) : g x = p*x ∨ g x = r/x := by
    rcases ht.1 _ hx with h|h
    · right;unfold g mass;rw [h];ring
    left;unfold g mass;rw [h];ring
  refine ⟨g,⟨hg,?_⟩,?_⟩
  · unfold g
    rw [sum_sub_distrib,aggregate,ht.2,sub_zero,hm]
  have hs : Y.filter (fun y => ¬d y = p*y) ⊆ Y.filter fun y => g y = p*y := by
    intro y hy
    obtain ⟨hy,hd⟩ := mem_filter.mp hy
    refine mem_filter.mpr ⟨hy,?_⟩
    unfold g mass
    rw [(ht.1 _ hy).resolve_left hd]
    ring
  have := card_le_card hs
  have := card_filter_add_card_filter_not (s := Y) (fun y => d y = p*y)
  omega

theorem reorder {d : ℂ → ℂ} (hi : Y.card = 3) (ht : transversal Y p r d)
    (hc : 2 ≤ (Y.filter fun y => d y = p*y).card) :
    ∃ a b c, Y = {a,b,c} ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      (p*a+p*b+p*c = 0 ∨ p*a+p*b+r/c = 0) := by
  obtain ⟨B,hb,hB⟩ := exists_subset_card_eq hc
  obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp hB
  have hs := hb.trans (filter_subset ..)
  obtain ⟨c,hC⟩ := card_eq_one.mp (show (Y \ {a,b}).card = 1 by
    rw [card_sdiff_of_subset hs,hi,card_pair hab])
  have hd := (mem_sdiff.mp (show c ∈ Y \ {a,b} by rw [hC];simp))
  simp only [mem_insert,mem_singleton,not_or] at hd
  have he : Y = {a,b,c} := by
    have h := union_sdiff_of_subset hs
    rw [hC] at h
    simpa using h.symm
  refine ⟨a,b,c,he,hab,Ne.symm hd.2.1,Ne.symm hd.2.2,?_⟩
  have h₁ := (mem_filter.mp (hb (mem_insert_self ..))).2
  have h₂ := (mem_filter.mp (hb (mem_insert_of_mem (mem_singleton_self b)))).2
  have hh := ht.2
  simp [he,hab,Ne.symm hd.2.1,Ne.symm hd.2.2,h₁,h₂,←add_assoc] at hh
  rcases ht.1 _ hd.1 with hf|hf
  · exact Or.inl (by rwa [hf] at hh)
  exact Or.inr (by rwa [hf] at hh)

end Triple

end Trace

end Directions
