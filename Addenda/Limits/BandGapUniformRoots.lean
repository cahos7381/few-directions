module

public import Addenda.Limits.BandGapUniformOrbit

/-!
# The cardinality of a nontrivial cluster of roots is bounded by eight times order times diameter
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter
open scoped Topology

open Wiring Wiring.Sectors

variable {P S : Finset ℂ} {C α D β δ r : ℝ} {M N : ℕ}

variable {x y a b w z : ℂ} {k h : ℕ}

theorem group_diameter (hh : 0 < h) (hs : S ⊆ roots h)
    (hn : 1 < S.card) (hd : ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖ ≤ r) :
    (S.card:ℝ) ≤ 8 * h * r := by
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp hn
  obtain ⟨⟨a,b⟩,hab,hmax⟩ := (S ×ˢ S).exists_max_image
    (fun e => ‖e.1-e.2‖) ⟨(x,y),mem_product.mpr ⟨hx,hy⟩⟩
  obtain ⟨ha,hb⟩ := mem_product.mp hab
  have hb' := roots_unit hh (hs hb)
  have hb₀ : b ≠ 0 := norm_pos_iff.mp (by rw [hb']; norm_num)
  have hw : a/b ∈ roots h := by
    rw [mem_roots hh, div_pow, (mem_roots hh).mp (hs ha), (mem_roots hh).mp (hs hb), div_one]
  have he : ‖a/b-1‖ = ‖a-b‖ := by rw [div_sub_one hb₀, norm_div, hb', div_one]
  have hp : 0 < ‖a/b-1‖ := by
    rw [he]
    exact (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)).trans_le
      (hmax (x,y) (mem_product.mpr ⟨hx,hy⟩))
  have hdiam (z) (hz : z ∈ S) (t) (ht : t ∈ S) : ‖z-t‖ ≤ ‖a/b-1‖ := by
    rw [he]
    exact hmax (z,t) (mem_product.mpr ⟨hz,ht⟩)
  have hc : (turns (a/b):ℝ) * S.card ≤ h := by
    exact_mod_cast turn_packing hh hs hw hp hdiam
  have hlo : 1/(8*‖a/b-1‖) ≤ (turns (a/b):ℝ) := by
    rw [turns, Nat.cast_add, Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  have hu := (mul_le_mul_of_nonneg_right hlo (Nat.cast_nonneg (α := ℝ) S.card)).trans hc
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity), he] at hu
  linarith [mul_le_mul_of_nonneg_left (hd a ha b hb) (Nat.cast_nonneg (α:=ℝ) h)]

end BandGap

end Directions
