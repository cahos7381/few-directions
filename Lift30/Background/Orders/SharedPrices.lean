module

public import Lift30.Background.Orders.SharedTurn

/-!
# Upper and lower estimates for the cost of the exceptional orbits
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Duo

open LinearBound Third Trim

variable {P Q A B I U : Finset ℂ} {p q x u v : ℂ} {n D h : ℕ}

local notation "C₀" => (fun z : ℂ => ‖z‖ = 1)

def price (P Q A B I : Finset ℂ) (h : ℕ) := h + ∑ p ∈ I, (domain P Q A B p).card

theorem Near.sight (a : Near P Q A B n D C₀) (l : Layers A B h 1 v)
    (i : Poles (P ∪ Q) (A ∪ B) I D)
    (hp : p ∈ (P ∪ Q) \ (A ∪ B)) (hx : x ∈ Duo.watched P Q A B p) :
    fan p x ∈ crossCodes A B ∪ I.biUnion (fun q => (domain P Q A B q).image (fan q)) := by
  by_cases h₀ : p = 0
  · subst p
    have c := l.align (a.at_zero l (mem_sdiff.mp hp).1)
    apply mem_union_left
    rw [c.palette,fan,sub_zero]
    rcases watched_mem.mp hx with ⟨_,hx⟩|⟨_,hx⟩
    · have ha : -x ∈ roots h := c.negative (mem_negs.mpr (by rwa [neg_neg]))
      rw [code_unit (c.swap.arc.unit hx),← neg_sq,pow_two]
      exact mul_mem_roots c.pos ha ha
    rw [code_unit (c.arc.unit hx),pow_two]
    exact mul_mem_roots c.pos (c.roots hx) (c.roots hx)
  apply mem_union_right
  rcases i.cover _ (mem_erase.mpr ⟨h₀,hp⟩) with h|h
  · exact mem_biUnion.mpr ⟨_,h,mem_image_of_mem _ (mem_union_left _ hx)⟩
  refine mem_biUnion.mpr ⟨_,h,mem_image.mpr ⟨-x,?_,?_⟩⟩
  · rw [domain_neg,neg_neg]
    exact mem_union_left _ hx
  rw [Filling.neg_fan,neg_neg]

theorem Near.upper (a : Near P Q A B n D C₀) (l : Layers A B h 1 v)
    (i : Poles (P ∪ Q) (A ∪ B) I D) :
    (crossCodes P Q).card ≤ price P Q A B I h + (D-1)^2 := by
  let F := fun p => (domain P Q A B p).image (fan p)
  let E := (P ∪ Q) \ (A ∪ B)
  have hs : crossCodes P Q ⊆ (crossCodes A B ∪ I.biUnion F) ∪ codes E := by
    intro d hd
    obtain ⟨x,hx,y,hy,hne,rfl⟩ := mem_cross.mp hd
    by_cases h₁ : x ∈ A
    · apply mem_union_left
      by_cases h₂ : y ∈ B
      · exact mem_union_left _ (mem_cross.mpr ⟨x,h₁,y,h₂,hne,rfl⟩)
      have he : y ∈ E := mem_sdiff.mpr ⟨mem_union_right _ hy,fun hh =>
        h₂ (a.trace'.symm ▸ (show y ∈ Q ∩ (A ∪ B) from mem_inter.mpr ⟨hy,hh⟩))⟩
      exact a.sight l i he (watched_mem.mpr (.inr ⟨hy,h₁⟩))
    have he : x ∈ E := mem_sdiff.mpr ⟨mem_union_left _ hx,fun hh =>
      h₁ (a.trace.symm ▸ (show x ∈ P ∩ (A ∪ B) from mem_inter.mpr ⟨hx,hh⟩))⟩
    by_cases h₂ : y ∈ B
    · rw [code_sub_swap]
      exact mem_union_left _ (a.sight l i he (watched_mem.mpr (.inl ⟨hx,h₂⟩)))
    have he' : y ∈ E := mem_sdiff.mpr ⟨mem_union_right _ hy,fun hh =>
      h₂ (a.trace'.symm ▸ (show y ∈ Q ∩ (A ∪ B) from mem_inter.mpr ⟨hy,hh⟩))⟩
    exact mem_union_right _ (code_sub_mem he he' hne)
  have hc : (I.biUnion F).card ≤ ∑ p ∈ I, (domain P Q A B p).card :=
    card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)
  unfold price
  have he : (codes E).card ≤ (D-1)^2 := i.extra
  linarith only [card_le_card hs,card_union_le (crossCodes A B ∪ I.biUnion F) (codes E),
    card_union_le (crossCodes A B) (I.biUnion F),he,hc,l.length]

theorem Layers.sites (l : Layers A B h 1 (-1)) (P Q : Finset ℂ) (p : ℂ) :
    domain P Q A B p ⊆ Directions.roots (2*h) := by
  have hf := both_double l.pos (union_subset l.roots l.negative)
  apply Subset.trans _ hf
  intro x hx
  rw [domain_mem] at hx
  rw [mem_both,mem_union,mem_union,mem_negs,mem_negs,neg_neg]
  tauto

theorem Near.raw_lower (a : Near P Q A B n D C₀) (l : Layers A B h 1 (-1))
    (hi : Set.InjOn symmetry ↑I) (hc : I.card = D-1)
    (hf : ∀ p ∈ I, p ≠ 0 ∧ ‖p‖ ≠ 1) :
    price P Q A B I h + 10*(D-1) ≤ (crossCodes P Q).card + 28*(D-1)^2 := by
  have hh : 0 < 2*h := by have := l.pos;omega
  have hu : crossCodes A B ⊆ layer (2*h) (-1) := by
    rw [l.palette]
    intro x hx
    rw [mem_layer hh (by norm_num),(even_two_mul h).neg_one_pow]
    exact (mem_roots hh).mp (twice_root l.pos hx)
  have hb := outside_budget _ I (domain P Q A B) hh hu
    (fun p _ => l.sites P Q p) hf hi
  have hs : crossCodes A B ∪ I.biUnion (fun p => outside (2*h) (domain P Q A B p) p) ⊆
      crossCodes P Q := by
    refine union_subset (part a.left a.swap.left) ?_
    intro x hx
    obtain ⟨p,hp,hx⟩ := mem_biUnion.mp hx
    exact a.seen (hf p hp).2 (mem_sdiff.mp hx).1
  rw [l.length,hc] at hb
  exact hb.trans (Nat.add_le_add_right (card_le_card hs) _)

theorem Near.lower (a : Near P Q A B n D C₀) (l : Layers A B h 1 (-1))
    (i : Poles (P ∪ Q) (A ∪ B) I D) :
    price P Q A B I h + 10*(D-1) ≤ (crossCodes P Q).card + 28*(D-1)^2 :=
  a.raw_lower l i.inj i.count (fun _ hp => (a.info i hp).2)

end Duo

end Directions
