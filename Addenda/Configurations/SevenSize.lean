module

public import Addenda.Configurations.SevenSums

/-!
# A nonzero common sum forces six singleton fibres and one pair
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

namespace Row

variable (q : Row S φ)
include q

theorem total_size : ∑ w ∈ roots 7, (part S φ w).card = 8 :=
  (card_eq_sum_card_fiberwise (s := S) (t := roots 7) (f := fun i => (φ i)^30)
    (fun _ hi => q.maps hi)).symm.trans q.size

theorem pos (he : mean S φ ≠ 0) (hw : w ∈ roots 7) : 1 ≤ (part S φ w).card := by
  by_contra! h
  apply he
  rw [←q.constant hw,card_eq_zero.mp (by omega : (part S φ w).card = 0),sum_empty]

theorem small (he : mean S φ ≠ 0) (hw : w ∈ roots 7) : (part S φ w).card ≤ 2 := by
  have ht := q.total_size
  rw [←add_sum_erase _ _ hw] at ht
  have hl : ∑ _ ∈ (roots 7).erase w, 1 ≤ ∑ z ∈ (roots 7).erase w, (part S φ z).card :=
    sum_le_sum (fun _ hz => q.pos he (erase_subset _ _ hz))
  rw [sum_const,smul_eq_mul,card_erase_of_mem hw,card_roots (by decide)] at hl
  omega

theorem unit_mean (he : mean S φ ≠ 0) : ‖mean S φ‖ = 1 := by
  have ht : ∑ w ∈ roots 7, (part S φ w).card < ∑ _ ∈ roots 7, 2 := by
    rw [q.total_size,sum_const,smul_eq_mul,card_roots (by decide)]
    decide
  obtain ⟨w,hw,hc⟩ := exists_lt_of_sum_lt ht
  have := q.pos he hw
  obtain ⟨i,hi⟩ := card_eq_one.mp (show (part S φ w).card = 1 by omega)
  have hm : i ∈ S := (mem_filter.mp (show i ∈ part S φ w by rw [hi];simp)).1
  rw [←q.constant hw,hi,sum_singleton,norm_pow,roots_unit (by decide) (q.sub i hm),one_pow]

omit q in
theorem pair_pow (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hh : a+b = c) : a^6 = c^6 := by
  have h₁ := triangle_prod (a := -c) (by rwa [norm_neg]) ha hb (by linear_combination hh)
  have h₂ : a^3 = -c^3 := by
    linear_combination (a^2+a*c)*hh - (a+c)*h₁
  rw [show 6 = 3*2 by decide,pow_mul,pow_mul,h₂,neg_sq]

theorem all_six (he : mean S φ ≠ 0) (hi : i ∈ S) : ((φ i)^91)^6 = (mean S φ)^6 := by
  have hw := q.maps hi
  have hm : i ∈ part S φ ((φ i)^30) := mem_filter.mpr ⟨hi,rfl⟩
  have ht := q.constant hw
  rw [←add_sum_erase _ _ hm] at ht
  have hc := q.small he hw
  have hd : ((part S φ ((φ i)^30)).erase i).card ≤ 1 := by rw [card_erase_of_mem hm];omega
  rcases Nat.eq_zero_or_pos ((part S φ ((φ i)^30)).erase i).card with h|h
  · rw [card_eq_zero.mp h,sum_empty,add_zero] at ht
    rw [ht]
  obtain ⟨j,hj⟩ := card_eq_one.mp (show ((part S φ ((φ i)^30)).erase i).card = 1 by omega)
  have hjs := (mem_filter.mp (mem_of_mem_erase
    (show j ∈ (part S φ ((φ i)^30)).erase i by rw [hj];simp))).1
  rw [hj,sum_singleton] at ht
  exact pair_pow (by rw [norm_pow,roots_unit (by decide) (q.sub i hi),one_pow])
    (by rw [norm_pow,roots_unit (by decide) (q.sub j hjs),one_pow]) (q.unit_mean he) ht

end Row

end Seven
end Triple

end Trace

end Directions
