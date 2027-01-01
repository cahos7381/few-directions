/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Geometry.CriticalCentrex

/-!
# A balanced point and an almost full subset in general position

A subset in general position missing at most one point must omit the
balanced point. In a chart in which the remaining points have antipodal
symmetry, the balanced point is the origin.
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical

namespace Directions.Critical

variable {P A : Finset ℂ} {o x : ℂ}

theorem Balanced.image (h : Balanced P o) (F : PlaneMap) :
    Balanced (P.image F) (F o) :=
  balanced_iff_median.mpr ((Median.affine_balance F h.mem).mpr h.median)

theorem Balanced.partner (h : Balanced P o) (hx : x ∈ P.erase o) :
    ∃ y ∈ P.erase o, y ≠ x ∧ ∃ r : ℝ, r < 0 ∧ y-o = r • (x-o) := by
  obtain ⟨hn, hx⟩ := mem_erase.mp hx
  obtain ⟨y, hy, r, hr, he⟩ := h.median.opp hx hn
  have hn₀ : x-o ≠ 0 := sub_ne_zero.mpr hn
  have hy₀ : y-o ≠ 0 := he.symm ▸ smul_ne_zero hr.ne hn₀
  refine ⟨y, mem_erase.mpr ⟨sub_ne_zero.mp hy₀,hy⟩, ?_, r, hr, he⟩
  intro hxy
  have h₁ : r = 1 := (smul_left_inj hn₀).mp (by rw [← he,hxy,one_smul])
  linarith

/-- If a general-position subset contains the centrex, each further point
of that subset requires a distinct omitted point. -/
theorem Balanced.general_through (h : Balanced P o) (hs : A ⊆ P) (hg : General A)
    (ho : o ∈ A) : 2*A.card ≤ P.card+1 := by
  have hi := hg.fan_injective ho (erase_subset o A) (notMem_erase _ _)
  have hf : (A.erase o).image (fan o) ⊆ (P \ A).image (fan o) := by
    intro d hd
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hd
    obtain ⟨y, hy, hyx, r, hr, he⟩ := h.partner (erase_subset_erase o hs hx)
    have hf : fan o y = fan o x := by simp only [fan, he, code_smul _ hr.ne]
    obtain ⟨hyo, hy⟩ := mem_erase.mp hy
    have hy' : y ∉ A := fun hyA => hyx (hi (mem_erase.mpr ⟨hyo,hyA⟩) hx hf)
    exact mem_image.mpr ⟨y, mem_sdiff.mpr ⟨hy,hy'⟩, hf⟩
  have hc := (card_le_card hf).trans card_image_le
  rw [card_image_of_injOn hi] at hc
  have := card_erase_add_one ho
  have := card_sdiff_add_card_eq_card hs
  omega

theorem Balanced.general_erase (h : Balanced P o) (hs : A ⊆ P) (hg : General A)
    (ha : 3 ≤ A.card) (hc : P.card ≤ A.card + 1) : P.erase o = A := by
  have ho : o ∉ A := fun ho => by have := h.general_through hs hg ho; omega
  have hsub : A ⊆ P.erase o := fun x hx =>
    mem_erase.mpr ⟨fun he => ho (he ▸ hx), hs hx⟩
  exact (eq_of_subset_of_card_le hsub (by have := card_erase_add_one h.mem; omega)).symm

private def along (o x : ℂ) : ℝ := o.re*x.re + o.im*x.im

private theorem closer (o x y : ℂ) (ho : o ≠ 0) (hx : 0 < det o x) {r : ℝ}
    (hr : r < 0) (he : y-o = r • (x-o)) :
    0 < det o (-y) ∧ along o (-y) / det o (-y) < along o x / det o x := by
  have he' : y = o + r • (x-o) := sub_eq_iff_eq_add'.mp he
  have hd : det o (-y) = -r * det o x := by
    rw [he']
    simp only [det, neg_re, neg_im, add_re, add_im, smul_re, smul_im, sub_re, sub_im,
      smul_eq_mul]
    ring
  have hu : along o (-y) = -r * along o x - (1-r) * normSq o := by
    rw [he',normSq_apply]
    simp only [along, neg_re, neg_im, add_re, add_im, smul_re, smul_im, sub_re, sub_im,
      smul_eq_mul]
    ring
  have hy : 0 < det o (-y) := hd.symm ▸ mul_pos (neg_pos.mpr hr) hx
  refine ⟨hy, (div_lt_div_iff₀ hy hx).mpr ?_⟩
  rw [hd, hu]
  have hp := mul_pos (mul_pos (show 0 < 1-r by linarith) (normSq_pos.mpr ho)) hx
  linarith

/-- Suppose the other points form a general-position set symmetric under
negation. Pair with a point across the centrex, then negate. If the centrex
is nonzero this strictly decreases a projective coordinate on a finite
nonempty set. -/
theorem Balanced.zero_of_antipodes (h : Balanced P o) (hg : General (P.erase o))
    (ha : 3 ≤ (P.erase o).card)
    (hs : ∀ x ∈ P.erase o, -x ∈ P.erase o) : o = 0 := by
  by_contra hn
  let T := (P.erase o).filter fun x => 0 < det o x
  have ht : T.Nonempty := by
    by_contra hem
    have hnat : ∀ x ∈ P.erase o, det o x ≤ 0 := fun x hx =>
      le_of_not_gt (fun he => hem ⟨x,mem_filter.mpr ⟨hx,he⟩⟩)
    have ho : -o.im ≠ 0 ∨ o.re ≠ 0 := by
      by_contra! he
      exact hn (Complex.ext he.2 (neg_eq_zero.mp he.1))
    have hc := hg.line_card (c := 0) ho (by
      intro x hx
      have h₁ := hnat x hx
      have h₂ := hnat (-x) (hs x hx)
      simp only [det, neg_re, neg_im] at h₁ h₂
      linarith)
    omega
  obtain ⟨x,hx,hmin⟩ := T.exists_min_image (fun x => along o x / det o x) ht
  obtain ⟨hx,hd⟩ := mem_filter.mp hx
  obtain ⟨y,hy,_,r,hr,he⟩ := h.partner hx
  obtain ⟨hd',hlt⟩ := closer o x y hn hd hr he
  exact hlt.not_ge (hmin (-y) (mem_filter.mpr ⟨hs y hy,hd'⟩))

end Directions.Critical
