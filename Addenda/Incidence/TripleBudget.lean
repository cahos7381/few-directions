module

public import Addenda.Incidence.TripleLoss

/-!
# A lower and upper estimate for each set of retained parameters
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

def rangeOK (A : Finset ℂ) (p : ℂ) (F : ℂ → ℂ → Finset ℂ) (h : ℕ) :=
  (seeds A p F).card + (window A p).card ≤ A.card ∧
  A.card ≤ (seeds A p F).card + (window A p).card + 5*(h-A.card)

theorem estimate (A : Finset ℂ) (p : ℂ) (F : ℂ → ℂ → Finset ℂ)
    (f g : ℂ → ℂ) (hs : ∀ x, F p x ⊆ {x,spin p x,f x,g x})
    (h₁ : (miss A (spin p)).card ≤ 3*(h-A.card))
    (h₂ : (miss A f).card ≤ h-A.card) (h₃ : (miss A g).card ≤ h-A.card) :
    rangeOK A p F h := by
  have ht : A ⊆ (seeds A p F ∪ window A p) ∪ (miss A (spin p) ∪ (miss A f ∪ miss A g)) := by
    intro x hx
    by_cases hb : bounded x p 420
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hx,hb⟩))
    by_cases hd : spin p x ∈ A ∧ f x ∈ A ∧ g x ∈ A
    · have hu : F p x ⊆ A := (hs x).trans (insert_subset hx
        (insert_subset hd.1 (insert_subset hd.2.1 (singleton_subset_iff.mpr hd.2.2))))
      exact mem_union_left _ (mem_union_left _ (mem_seeds.mpr ⟨hx,hb,hu⟩))
    apply mem_union_right
    simp only [miss,mem_union,mem_filter,hx,true_and]
    by_cases h₀ : spin p x ∈ A
    · by_cases h' : f x ∈ A
      · exact Or.inr (Or.inr fun e => hd ⟨h₀,h',e⟩)
      exact Or.inr (Or.inl h')
    exact Or.inl h₀
  have hd : Disjoint (seeds A p F) (window A p) := disjoint_left.mpr fun _ hx hy =>
    (mem_seeds.mp hx).2.1 (mem_filter.mp hy).2
  have hu : seeds A p F ∪ window A p ⊆ A := union_subset (filter_subset ..) (filter_subset ..)
  have hv := (card_le_card ht).trans (card_union_le ..)
  rw [card_union_of_disjoint hd] at hv
  have hm := card_union_le (miss A (spin p)) (miss A f ∪ miss A g)
  have := card_union_le (miss A f) (miss A g)
  exact ⟨by rw [←card_union_of_disjoint hd];exact card_le_card hu,by omega⟩

namespace Grid

variable (g : Grid O A u h)
include g

theorem estimates (ht : 3 ∣ h) :
    rangeOK A (code u) first h ∧ rangeOK A (code u) second h := by
  have hw := cube_in g.pos ht
  have hw' : cube^2 ∈ roots h := by rw [pow_two];exact mul_mem_roots g.pos hw hw
  have hs := spin_cost g.pos g.even g.sub g.old
  constructor
  · exact estimate _ _ _ _ _ (fun x => by rw [first,triangle,satellites,insert_comm])
      hs (rotate_cost g.pos g.sub hw) (rotate_cost g.pos g.sub hw')
  exact estimate _ _ _ _ _ (fun x => Subset.refl _)
    hs (invert_cost g.pos g.sub hw g.old) (invert_cost g.pos g.sub hw' g.old)

theorem bound (ht : 3 ∣ h) :
    4*A.card ≤ 3*(remainder A u).card + 4*(window A (code u)).card + 20*(h-A.card) ∧
    3*(remainder A u).card + 4*(window A (code u)).card ≤
      4*A.card + 3*(remainder (window A (code u)) u).card := by
  obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ := g.estimates ht
  have := g.formula
  omega

theorem complete (ht : 3 ∣ h) (hc : A.card = h) :
    3*(remainder A u).card + 4*(window A (code u)).card =
      4*h + 3*(remainder (window A (code u)) u).card := by
  obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ := g.estimates ht
  have := g.formula
  omega

end Grid

end Triple

end Trace

end Directions
