/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Local.LCCover

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace LocalSize

/-! Enlargement and replacement costs for the local logarithmic potential. -/

namespace Frame

open Real

variable {q : ℂ} {n D P : ℕ} {B : Finset ℂ} (F : Frame q n D P B)

theorem enlarge_energy (A : Finset ℂ) :
    energy A F.large ≤ energy A F.small + (A.card:ℝ)*D := by
  have hh (x : ℂ) (hx : x∈A) :
      log (volume A F.large x) ≤ log (volume A F.small x) + volume A F.large x / volume A F.small x := by
    rw [←sub_le_iff_le_add',←log_div (vol_pos (F.enlarge _ F.zero) hx).ne' (vol_pos F.zero hx).ne']
    exact log_le_self (div_nonneg (vol_nonneg ..) (vol_nonneg ..))
  have he := sum_le_sum hh
  rw [sum_add_distrib] at he
  exact he.trans (add_le_add_right (F.ratio_estimate A A) _)

theorem insert_cost {A C : Finset ℂ} (h : C⊆A) :
    energy A F.small ≤ energy C F.small + ((A \ C).card:ℝ)*(log A.card+D) := by
  have hh (x : ℂ) (hx : x∈C) :
      log (volume A F.small x) ≤
        log (volume C F.small x) + volume (A \ C) F.large x / volume C F.small x := by
    have hp := vol_pos F.zero hx
    have hq := vol_pos F.zero (h hx)
    have hv : volume (A \ C) F.small x ≤ volume (A \ C) F.large x :=
      Nat.cast_le.mpr (card_le_card (show hood (A \ C) F.small x ⊆ hood (A \ C) F.large x from fun y h => member.mpr ⟨(member.mp h).1,F.enlarge _ (member.mp h).2⟩))
    rw [←sub_le_iff_le_add',←log_div hq.ne' hp.ne']
    apply (log_le_sub_one_of_pos (div_pos hq hp)).trans
    rw [vol_diff h,add_div,div_self hp.ne',add_sub_cancel_left]
    exact div_le_div_of_nonneg_right hv hp.le
  have he := sum_le_sum hh
  rw [sum_add_distrib] at he
  have hu := he.trans (add_le_add_right (F.ratio_estimate C (A \ C)) _)
  have hv : ∑ x∈A \ C, log (volume A F.small x) ≤ ∑ _x∈A \ C, log A.card :=
    sum_le_sum fun x hx => log_le_log (vol_pos F.zero (mem_sdiff.mp hx).1) (vol_upper ..)
  rw [sum_const,nsmul_eq_mul] at hv
  unfold energy
  rw [←sum_sdiff h]
  linarith only [hu,hv]

theorem replace_cost (A C : Finset ℂ) :
    energy A F.small ≤ energy C F.small + ((A \ C).card:ℝ)*(log A.card+D) := by
  have hh := F.insert_cost (A:=A) (C:=A∩C) inter_subset_left
  rw [sdiff_inter_self_left] at hh
  exact hh.trans (add_le_add_left (energy_mono F.zero inter_subset_right) _)

end Frame

end LocalSize

end ComplexGap

end Directions.Critical
