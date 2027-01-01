/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Geometry.CriticalBasic
public import Directions.Reduction.JamisonMedian

/-!
# The centrex in an odd critical configuration

Transfer the stationary-median theorem to arbitrary pairs of opposite open rays.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.Critical

variable {P : Finset ℂ} {o x v : ℂ}

/-- The direction budget of an odd critical set is exact. -/
theorem count_add_one (h : Critical P) : (lines P).card + 1 = P.card := by
  have hb := h.count
  rw [card_lines] at hb ⊢
  have hl := Ungar.direction h.noncol
  obtain ⟨k, hk⟩ := h.odd
  omega

theorem exact_count (h : Critical P) : (lines P).card = P.card - 1 := by
  have := h.count_add_one
  omega

theorem rayPts_pos_smul (P : Finset ℂ) (o v : ℂ) {t : ℝ} (ht : 0 < t) :
    rayPts P o (t • v) = rayPts P o v := by
  ext p
  rw [mem_rayPts, mem_rayPts, and_congr_right_iff]
  intro _
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s*t, mul_pos hs ht, by rw [smul_smul]⟩
  rintro ⟨s, hs, rfl⟩
  exact ⟨s/t, div_pos hs ht, by rw [smul_smul, div_mul_cancel₀ s ht.ne']⟩

theorem forward_ray (P : Finset ℂ) (o x : ℂ) :
    Median.forward P o x = rayPts P o (x-o) := by
  ext y
  simp only [Median.forward, mem_filter, mem_rayPts, sub_eq_iff_eq_add']

theorem backward_ray (P : Finset ℂ) (o x : ℂ) :
    Median.backward P o x = rayPts P o (-(x-o)) := by
  ext y
  rw [Median.backward, mem_filter, mem_rayPts, and_congr_right_iff]
  intro _
  constructor
  · rintro ⟨s, hs, h⟩
    exact ⟨-s, neg_pos.mpr hs, by rw [neg_smul, smul_neg, neg_neg, ← sub_eq_iff_eq_add', h]⟩
  rintro ⟨s, hs, h⟩
  exact ⟨-s, neg_lt_zero.mpr hs, by rw [neg_smul, sub_eq_iff_eq_add', h, smul_neg]⟩

theorem Balanced.median (h : Balanced P o) : Median.Balanced P o := by
  refine ⟨h.mem, fun x _ hx => ?_⟩
  rw [forward_ray, backward_ray]
  exact h.opposite _ (sub_ne_zero.mpr hx)

private theorem opposite_of_nonempty (h : Median.Balanced P o)
    (hv : v ≠ 0) (hx : (rayPts P o v).Nonempty) :
    (rayPts P o v).card = (rayPts P o (-v)).card := by
  obtain ⟨x, hx⟩ := hx
  obtain ⟨hx, t, ht, he⟩ := mem_rayPts.mp hx
  have hs : x-o = t • v := sub_eq_iff_eq_add'.mpr he
  have hn : x ≠ o := sub_ne_zero.mp (hs.symm ▸ smul_ne_zero ht.ne' hv)
  have hb := h.2 x hx hn
  rwa [forward_ray, backward_ray, hs, ← smul_neg, rayPts_pos_smul P o _ ht,
    rayPts_pos_smul P o _ ht] at hb

theorem balanced_iff_median : Balanced P o ↔ Median.Balanced P o := by
  refine ⟨Balanced.median, fun h => ⟨h.1, fun v hv => ?_⟩⟩
  by_cases h₁ : (rayPts P o v).Nonempty
  · exact opposite_of_nonempty h hv h₁
  by_cases h₂ : (rayPts P o (-v)).Nonempty
  · simpa only [neg_neg] using (opposite_of_nonempty h (neg_ne_zero.mpr hv) h₂).symm
  rw [not_nonempty_iff_eq_empty.mp h₁, not_nonempty_iff_eq_empty.mp h₂]

theorem Balanced.unique (ho : Balanced P o) (hx : Balanced P x) : o = x :=
  ho.median.unique hx.median

/-- Every odd critical configuration has a unique centrex. -/
theorem center (h : Critical P) : ∃! o, Balanced P o := by
  have hc := h.count_add_one
  rw [card_lines] at hc
  obtain ⟨o, ho, _⟩ := Median.center h.noncol hc
  exact ⟨o, balanced_iff_median.mpr ho, fun _ hx => hx.median.unique ho⟩

end Directions.Critical
