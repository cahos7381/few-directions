module

public import Directions.Occupancy.RobustHull

/-!
# Exact direction counts after arbitrary deletions

Each radial direction is supported by a radius and (h-1)/2 disjoint chords
in the other polygon. Each mixed direction has h disjoint chords. Thus
deleting fewer than h/2 vertices cannot remove even one direction.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

variable {P Y : Finset ℂ} {h n m : ℕ} {d : ℂ}

def diagonal (Y : Finset ℂ) (d : ℂ) := Y.filter (fun y => y ^ 2 = -d)

theorem diagonal_le_one (ho : Odd h) (hs : Y ⊆ rim h) :
    (diagonal Y d).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨hx, he⟩ := mem_filter.mp hx
  obtain ⟨hy, hf⟩ := mem_filter.mp hy
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp (he.trans hf.symm)).resolve_right
    (fun h => rim_no_opposite ho.pos ho (hs hy) (h ▸ hs hx))

theorem direction_absent (ho : Odd h) (hs : Y ⊆ rim h) (hd : d ≠ 0)
    (hf : ∀ y ∈ Y, -d / y ∈ rim h) (hn : d ∉ codes P) :
    Y.card ≤ (Y \ P).card + (rim h \ P).card + (diagonal Y d).card := by
  let f (y : ℂ) := -d / y
  have hi : Function.Injective f := by
    intro x y he
    simp only [f, div_eq_mul_inv, mul_right_inj' (neg_ne_zero.mpr hd), inv_inj] at he
    exact he
  have ha : (Y ∩ P).image f ⊆ (rim h \ P) ∪ diagonal Y d := by
    intro w hw
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hw
    obtain ⟨hy, hp⟩ := mem_inter.mp hy
    have hu := rim_unit ho.pos (hs hy)
    have he : f y * y = -d := div_mul_cancel₀ _ (unit_ne hu)
    by_cases hm : f y ∈ P
    · have heq : f y = y := by
        by_contra hne
        have hmem := code_sub_mem hm hp hne
        rw [code_chord (rim_unit ho.pos (hf y hy)) hu hne, he, neg_neg] at hmem
        exact hn hmem
      rw [heq] at he ⊢
      exact mem_union_right _ (mem_filter.mpr ⟨hy, by rwa [sq]⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨hf y hy, hm⟩)
  have hle := (card_le_card ha).trans (card_union_le _ _)
  rw [card_image_of_injective _ hi] at hle
  have := card_sdiff_add_card_inter Y P
  omega

theorem direction_retained_of_radius (ho : Odd h) (hp : 0 ∈ P)
    (ht : 2 * (rim h \ P).card < h) (hs : Y ⊆ rim h) (hy : Y.card = h)
    (hf : ∀ y ∈ Y, -d / y ∈ rim h) {x : ℂ} (hx : x ∈ rim h) (hn : x ∉ Y)
    (he : x ^ 2 = d) : d ∈ codes P := by
  by_contra hd
  have hu := rim_unit ho.pos hx
  have hxp : x ∉ P := by
    intro hm
    have hmem := code_sub_mem hm hp (unit_ne hu)
    rw [sub_zero, code_unit hu, he] at hmem
    exact hd hmem
  have hss : Y \ P ⊂ rim h \ P :=
    ⟨sdiff_subset_sdiff hs (Subset.refl _),
      fun h => hn (mem_sdiff.mp (h (mem_sdiff.mpr ⟨hx, hxp⟩))).1⟩
  have hlt := card_lt_card hss
  have hd0 : d ≠ 0 := he ▸ pow_ne_zero _ (unit_ne hu)
  have := direction_absent ho hs hd0 hf hd
  have := diagonal_le_one (d := d) ho hs
  omega

theorem codes_after_deletions (ho : Odd h) (hp : 0 ∈ P)
    (hs : P ⊆ model h) (ht : 2 * (rim h \ P).card < h) : codes P = palette h := by
  have h0 := ho.pos
  have hdis := disjoint_left.mp (roots_disjoint_layer h0 I_ne_zero (rot_ne_one ho))
  have hL : roots h ⊆ rim h := subset_union_left
  have hR : layer h I ⊆ rim h := subset_union_right
  refine Subset.antisymm ((codes_mono hs).trans (codes_model_subset h0 ho)) ?_
  intro d hd
  rcases mem_union.mp hd with hd | hd
  · rcases mem_union.mp hd with hd | hd
    · obtain ⟨x, hx, he⟩ := exists_sqrt_root ho hd
      refine direction_retained_of_radius ho hp ht hR (card_layer h0 I_ne_zero) ?_
        (hL hx) (hdis hx) he
      intro y hy
      apply hR
      rw [mem_layer h0 I_ne_zero, div_pow, ho.neg_pow, (mem_roots h0).mp hd,
        (mem_layer h0 I_ne_zero).mp hy, div_eq_iff (pow_ne_zero _ I_ne_zero), ← sq, rot_sq ho]
    · obtain ⟨w, hw, rfl⟩ := mem_image.mp hd
      obtain ⟨x, hx, he⟩ := exists_sqrt_root ho hw
      have hu := mem_image_of_mem (I * ·) hx
      refine direction_retained_of_radius ho hp ht hL (card_roots h0) ?_ (hR hu)
        (fun hm => hdis hm hu) (by rw [mul_pow, I_sq, he])
      intro y hy
      apply hL
      rw [neg_one_mul, neg_neg, mem_roots h0, div_pow, (mem_roots h0).mp hw,
        (mem_roots h0).mp hy, one_div, inv_one]
  · by_contra hn
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hd
    have hu := mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (unit_ne (roots_unit h0 hw))
    have hf (y : ℂ) (hy : y ∈ roots h) : -(-I * w) / y ∈ rim h := by
      apply hR
      rw [neg_mul, neg_neg, mem_layer h0 I_ne_zero, div_pow, mul_pow, (mem_roots h0).mp hw,
        (mem_roots h0).mp hy, mul_one, div_one]
    have he : diagonal (roots h) (-I * w) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro y hy
      obtain ⟨hy, he⟩ := mem_filter.mp hy
      rw [neg_mul, neg_neg] at he
      have hm := mul_mem_roots h0 hy hy
      rw [← sq, he] at hm
      exact hdis hm (mem_image_of_mem _ hw)
    have hl := direction_absent ho hL hu hf hn
    have hl' := card_le_card (sdiff_subset_sdiff hL (Subset.refl P))
    rw [he, card_empty, card_roots h0] at hl
    omega

theorem deletion_count (ho : Odd h) (hp : 0 ∈ P) (hs : P ⊆ model h) :
    (rim h \ P).card + P.card = 2 * h + 1 := by
  have he : model h \ P = rim h \ P := by
    ext x
    simp only [model, mem_sdiff, mem_insert]
    grind
  rw [← he, card_sdiff_add_card_eq_card hs, card_model ho.pos ho]

/-- Every choice of fewer than h/2 deleted rim vertices works. -/
theorem arbitrary_deletions (hh : 3 ≤ h) (ho : Odd h) (hp : 0 ∈ P) (hs : P ⊆ model h)
    (ht : 2 * (rim h \ P).card < h) :
    General P ∧ SingleInterior P 0 ∧ (lines P).card = 3 * h ∧ ¬OnConic P := by
  refine ⟨(general_model ho.pos ho).mono hs, singleInterior_after_deletions hh ho hp hs ht,
    by rw [card_lines, codes_after_deletions ho hp hs ht, card_palette ho.pos ho], ?_⟩
  apply not_onConic_of_five (S := P.erase 0) _ _ (erase_subset ..) hp
  · have := deletion_count ho hp hs
    rw [card_erase_of_mem hp]
    omega
  · intro z hz
    obtain ⟨hn, hm⟩ := mem_erase.mp hz
    exact rim_unit ho.pos ((mem_insert.mp (hs hm)).resolve_left hn)

end Directions
