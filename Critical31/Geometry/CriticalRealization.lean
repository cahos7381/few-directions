/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Geometry.CriticalPartition

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! The normalized configuration realizes the finite chart hypotheses. -/

open Complex
variable {P Q : Finset ℂ} {o p q u v w z : ℂ} {F : PlaneMap}
  {A B D E : Finset ℝ} {x y t s a b c d e : ℝ} {i j k m n r : ℕ}

namespace Normalized

theorem base_spoke (h : Normalized P) : spokeAt P 0 = I := by
  rw [spokeAt,h.initial]
  rfl

theorem cost (h : Normalized P) : (angles P).card + 1 ≤
    2 * (radii P 1).card + 2 * ∑ i ∈ range (spokes P).card, (radii P (spokeAt P i)).card := by
  rw [angles_exact h.horizontal]
  have := count_partition h.bal
  have := h.crit.count
  omega

def chart (h : Normalized P) : Chart where
  r := (spokes P).card
  a := radii P 1
  a' := radii P (-1)
  D := angles P
  b := value (spokes P)
  U i := radii P (spokeAt P i)
  V i := radii P (-(spokeAt P i))
  large := by rw [radii_card P one_ne_zero]; exact h.max.large
  positive _ := radii_pos one_ne_zero
  positive' _ := radii_pos (neg_ne_zero.mpr one_ne_zero)
  count := radii_balance h.bal one_ne_zero
  some := card_pos.mpr ⟨_,h.zero⟩
  base := h.initial
  strict _ _ := value_lt
  up _ hi := upper_exists h.bal (value_mem hi)
  unit := (mem_radii (spokeAt_ne _ _)).mpr ⟨zero_lt_one,by rw [one_smul,h.base_spoke]; exact h.first⟩
  hU _ _ _ := radii_pos (spokeAt_ne _ _)
  hV _ _ _ := radii_pos (neg_ne_zero.mpr (spokeAt_ne _ _))
  balance _ _ := radii_balance h.bal (spokeAt_ne _ _)
  bound i _ := by
    rw [radii_card P (spokeAt_ne _ _),radii_card P one_ne_zero]
    exact h.max.max _
  cost := h.cost
  along _ hi := spokes_subset h.bal.mem (value_mem hi)
  plus _ _ _ hx _ hu := chord_axis (radii_mem one_ne_zero hx)
    (radii_mem (spokeAt_ne _ _) hu) (radii_pos (spokeAt_ne _ _) hu).ne'
  minus i _ x hx u hu := by
    have h₁ := radii_mem (neg_ne_zero.mpr one_ne_zero) hx
    have h₂ := radii_mem (neg_ne_zero.mpr (spokeAt_ne _ _)) hu
    rw [smul_neg,←neg_smul] at h₁ h₂
    simpa only [neg_div_neg_eq] using chord_axis h₁ h₂
      (neg_ne_zero.mpr (radii_pos (neg_ne_zero.mpr (spokeAt_ne _ _)) hu).ne')
  high i _ x hx u hu := by
    have h₁ := radii_mem one_ne_zero hx
    have h₂ := radii_mem (neg_ne_zero.mpr (spokeAt_ne _ _)) hu
    rw [smul_neg,←neg_smul] at h₂
    simpa only [div_neg,sub_neg_eq_add] using chord_axis h₁ h₂
      (neg_ne_zero.mpr (radii_pos (neg_ne_zero.mpr (spokeAt_ne _ _)) hu).ne')
  low i _ x hx u hu := by
    have h₁ := radii_mem (neg_ne_zero.mpr one_ne_zero) hx
    have h₂ := radii_mem (spokeAt_ne _ _) hu
    rw [smul_neg,←neg_smul] at h₁
    simpa only [neg_div,sub_neg_eq_add] using chord_axis h₁ h₂ (radii_pos (spokeAt_ne _ _) hu).ne'
  cross _ _ _ _ _ hu _ hv := chord_pair (radii_mem (spokeAt_ne _ _) hu)
    (radii_mem (neg_ne_zero.mpr (spokeAt_ne _ _)) hv)
    (radii_pos (spokeAt_ne _ _) hu) (radii_pos (neg_ne_zero.mpr (spokeAt_ne _ _)) hv)

theorem chart_cases (h : Normalized P) (hp : p ∈ P) :
    p = 0 ∨ (∃ x ∈ h.chart.a, p = x • (1:ℂ)) ∨
      (∃ x ∈ h.chart.a', p = x • (-1:ℂ)) ∨
      ∃ i < h.chart.r, (∃ x ∈ h.chart.U i, p = x • spoke (h.chart.b i)) ∨
        (∃ x ∈ h.chart.V i, p = x • -spoke (h.chart.b i)) := point_cases hp

end Normalized

end Directions.Critical
