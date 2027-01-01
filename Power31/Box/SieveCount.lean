/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Box.SieveRay

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Box

/-! Distinct positive multiples of visible vectors are disjoint. -/

variable {d m a b : ℕ} {v : Diff d}

def multiples (d m a : ℕ) :=
  (visible d (m/a)).image fun v => a • v

theorem multiples_sub (d m a : ℕ) : multiples d m a ⊆ cube d m := by
  intro v hv
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
  apply cube_abs.mpr
  intro i
  rw [Pi.smul_apply,nsmul_eq_mul,abs_mul,Int.abs_natCast]
  have hh := mul_le_mul_of_nonneg_left (cube_abs.mp (mem_filter.mp hw).1 i)
    (show 0 ≤ (a:ℤ) by omega)
  exact hh.trans (by exact_mod_cast Nat.mul_div_le m a)

theorem multiples_card (d m : ℕ) (ha : 0 < a) :
    (multiples d m a).card = (visible d (m/a)).card := by
  unfold multiples
  apply card_image_of_injective
  intro x y he
  funext i
  have hh := congrFun he i
  simp only [Pi.smul_apply,nsmul_eq_mul] at hh
  exact mul_left_cancel₀ (show (a:ℤ) ≠ 0 by omega) hh

theorem multiples_disjoint (d m : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    Disjoint (multiples d m a) (multiples d m b) := by
  refine disjoint_left.mpr ?_
  intro v hv hw
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
  obtain ⟨y,hy,he⟩ := mem_image.mp hw
  rcases hab.lt_or_gt with h|h
  · exact (mem_filter.mp hx).2 y b a ha h he
  exact (mem_filter.mp hy).2 x a b hb h he.symm

/-- This estimate holds for every truncation length and needs no asymptotic error term. -/
theorem visible_sum (d m n : ℕ) :
    (∑ j ∈ range n, (visible d (m/(j+1))).card) ≤ (2*m+1)^d := by
  let f (j : ℕ) := multiples d m (j+1)
  have hd : (↑(range n) : Set ℕ).PairwiseDisjoint f := by
    intro i _ j _ hij
    exact multiples_disjoint d m (Nat.succ_pos i) (Nat.succ_pos j)
      (fun h => hij (Nat.succ.inj h))
  have hs : (range n).biUnion f ⊆ cube d m :=
    biUnion_subset.mpr fun j _ => multiples_sub d m (j+1)
  rw [←cube_card]
  apply le_trans _ (card_le_card hs)
  rw [card_biUnion hd]
  exact le_of_eq (sum_congr rfl (fun j _ => (multiples_card d m (Nat.succ_pos j)).symm))

end Directions.BandGap.Lift.Box
