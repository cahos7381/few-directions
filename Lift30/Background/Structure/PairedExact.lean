module

public import Lift30.Background.Structure.SkipInside

/-!
# Exact counting of the new directions contributed by opposite poles
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trim

open Chord

variable {A D : Finset ℂ} {p x y : ℂ} {h : ℕ}

/-- No collinear triples after adjoining opposite poles, provided that
neither retained semi-polygon contains both endpoints of a secant, and
the axis avoids the retained vertices. -/
theorem general (hu : Phase.UnitSet A) (hp : p ≠ 0) (ho : ‖p‖ ≠ 1)
    (hf : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬Through p x y)
    (hg : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬Through p (-x) (-y))
    (ha : ∀ x ∈ A, ¬Through p (-x) x) : General (figure A p) := by
  have hcol : Set.InjOn (fan p) ↑A := by
    intro x hx y hy he
    by_contra hn
    exact hf _ hx _ hy hn (Twin.secant_of_fan ho (hu _ hx) (hu _ hy) hn he)
  have hax (x) (hx : x ∈ A) : fan (-p) x ≠ fan (-p) p := by
    intro e
    have h₁ : -p ≠ x := fun h => ho (by rw [←norm_neg,h,hu _ hx])
    have h₂ : -p ≠ p := fun h => hp (neg_eq_self.mp h)
    have h₃ : x ≠ p := fun h => ho (h ▸ hu _ hx)
    have heq : fan p (-x) = fan p x := by
      rw [Filling.neg_fan,fan_chord h₁ h₂ h₃ e,fan,code_sub_swap]
    apply ha _ hx
    exact Twin.secant_of_fan ho (by rw [norm_neg,hu _ hx]) (hu _ hx)
      (fun e => unit_ne (hu _ hx) (neg_eq_self.mp e)) heq
  apply Twin.general_add (Filling.general_fan hu hcol)
  intro x hx y hy e
  rcases mem_insert.mp hx with rfl|hx
  · exact ((mem_insert.mp hy).resolve_right (fun hy => hax _ hy e.symm)).symm
  rcases mem_insert.mp hy with hyy|hy
  · rw [hyy] at e; exact (hax _ hx e).elim
  rw [←Filling.neg_fan,←Filling.neg_fan] at e
  by_contra hn
  exact hg _ hx _ hy hn (Twin.secant_of_fan ho (by rw [norm_neg,hu _ hx])
    (by rw [norm_neg,hu _ hy]) (neg_inj.not.mpr hn) e)

theorem root_fan (hh : 0 < h) (he : Even h) (ho : ‖p‖ ≠ 1)
    (hx : x ∈ roots h) : fan p x ∈ roots h ↔ ∃ y ∈ roots h, Through p x y := by
  have hu := roots_unit hh hx
  constructor
  · intro hd
    exact ⟨partner p x,partner_mem hh hx (mem_image.mpr
      ⟨_,Moving.neg_root hh he hd,by rw [neg_one_mul,neg_neg]⟩),through_partner hu ho⟩
  rintro ⟨y,hy,hs⟩
  rw [hs.fan_eq hu ho]
  exact Moving.neg_root hh he (mul_mem_roots hh hx hy)

theorem axis_out (hg : General (figure A p)) (hu : Phase.UnitSet A) (hp : p ≠ 0)
    (ho : ‖p‖ ≠ 1) (hx : x ∈ both A) : fan p x ≠ code p := by
  rcases mem_both.mp hx with h|h
  · exact axis_distinct hg (plus ..) (minus ..) hp (sub A p h) (hu x h) ho
  have hh := axis_distinct hg (minus ..) (show - -p ∈ figure A p by rw [neg_neg];exact plus ..)
    (neg_ne_zero.mpr hp) (sub A p h) (hu _ h) (by rwa [norm_neg])
  rwa [←Filling.neg_fan,neg_neg,code_neg] at hh

/-- D records the vertices in the symmetrized polygon for which the
line to p has an old direction. No injectivity of the full fan is assumed. -/
theorem exact_count (hh : 0 < h) (he : Even h) (ha : OneLayer A h)
    (hp : p ≠ 0) (ho : ‖p‖ ≠ 1) (hg : General (figure A p))
    (hd : D ⊆ both A) (hf : ∀ x ∈ both A, fan p x ∈ roots h ↔ x ∈ D) :
    (lines (figure A p)).card + D.card = h + (both A).card + (if code p ∈ roots h then 0 else 1) := by
  have hu : Phase.UnitSet A := fun _ hx => roots_unit hh (ha.sub hx)
  have hs := double hh he ha.sub
  let B := both A \ D
  have hn (x) (hx : x ∈ B) : fan p x ∉ roots h :=
    fun e => (mem_sdiff.mp hx).2 ((hf _ (mem_sdiff.mp hx).1).mp e)
  have hi : Set.InjOn (fan p) ↑B := by
    intro x hx y hy e
    by_contra hn'
    have hx' := hs (mem_sdiff.mp hx).1
    have hy' := hs (mem_sdiff.mp hy).1
    exact hn _ hx ((root_fan hh he ho hx').mpr ⟨y,hy',
      Twin.secant_of_fan ho (roots_unit hh hx') (roots_unit hh hy') hn' e⟩)
  have hdis : Disjoint (roots h) (B.image (fan p)) := by
    apply disjoint_left.mpr
    intro z hz hm
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
    exact hn _ hx hz
  have hex : roots h ∪ (both A).image (fan p) = roots h ∪ B.image (fan p) := by
    apply Subset.antisymm _ (union_subset_union (Subset.refl _) (image_mono _ sdiff_subset))
    apply union_subset subset_union_left
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    by_cases h : x ∈ D
    · exact mem_union_left _ ((hf _ hx).mpr h)
    exact mem_union_right _ (mem_image_of_mem _ (mem_sdiff.mpr ⟨hx,h⟩))
  have hct : (roots h ∪ B.image (fan p)).card + D.card = h+(both A).card := by
    rw [card_union_of_disjoint hdis,card_roots hh,card_image_of_injOn hi,add_assoc,
      show B.card+D.card = (both A).card from card_sdiff_add_card_eq_card hd]
  rw [card_lines,directions hu hp ho,old hh he ha,hex]
  split
  next h => rw [insert_eq_of_mem (mem_union_left _ h),add_zero,hct]
  next h =>
    rw [card_insert_of_notMem]
    · omega
    intro e
    obtain ⟨x,hx,he⟩ := mem_image.mp ((mem_union.mp e).resolve_left h)
    exact axis_out hg hu hp ho (mem_sdiff.mp hx).1 he

end Trim

end Directions
