/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Growth.CGKhovLead
public import Toric31.Growth.CGShape

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Automatic power growth for sets of complex numbers. -/

namespace ComplexGap

namespace Shape

open Wulff
open scoped Topology

open scoped Pointwise

variable {x : ℂ} {L : Finset ℂ}

theorem finite_growth (L : Finset ℂ) :
    ∃ d : ℕ, ∃ κ : ℝ, 0<κ ∧ Asymptotic L d κ := by
  apply Khovanskii.asymptotic (u:=fun n => ((insert 1 L)^n).card)
  · exact fun _ => card_pos.mpr ⟨1,one_mem_pow (mem_insert_self ..)⟩
  exact khovanskii ℝ (insert 1 L)

theorem infinite_growth (hx : x∈L) (hz : x≠0) (hi : Infinite x) :
    ∃ d : ℕ, ∃ κ : ℝ, 1≤d ∧ 0<κ ∧ Asymptotic L d κ := by
  have hs {m n : ℕ} (hm : m<n) : x^m≠x^n := by
    intro he
    apply hi (n-m) (Nat.sub_pos_of_lt hm)
    apply mul_left_cancel₀ (pow_ne_zero m hz)
    rw [←pow_add,Nat.add_sub_of_le hm.le,mul_one,he]
  have hj : Function.Injective (fun n : ℕ => x^n) := by
    intro m n he
    exact le_antisymm (le_of_not_gt fun h => hs h he.symm) (le_of_not_gt fun h => hs h he)
  have hmin (n : ℕ) : n≤((insert 1 L)^n).card := by
    have hp : (range n).image (fun i => x^i) ⊆ (insert 1 L)^n := by
      intro y hy
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
      exact pow_subset_pow_right (mem_insert_self ..) (mem_range.mp hi).le
        (pow_mem_pow (mem_insert_of_mem hx))
    simpa only [card_image_of_injective _ hj,card_range] using card_le_card hp
  obtain ⟨d,κ,hκ,ht⟩ := finite_growth L
  refine ⟨d,κ,?_,hκ,ht⟩
  by_contra! hd
  have hh := Khovanskii.lower_powers (u:=fun n => ((insert 1 L)^n).card) ht hd
  apply not_le.mpr (zero_lt_one' ℝ)
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hh
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [pow_one,one_le_div (by positivity)]
  exact Nat.cast_le.mpr (hmin n)

end Shape

end ComplexGap

end Directions.Critical
