/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.LatticeRank

/-!
# From local empirical diffuseness to few pairs with nearby speeds
-/

@[expose] public section
noncomputable section
open Finset Filter Metric
open scoped Classical

namespace Directions.LatticeGap

variable {v : ℤ → ℝ}

def Diffuse (v : ℤ → ℝ) : Prop :=
  ∀ (x : ℝ) (q : ℕ), ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ r in atTop,
    q*((ranks r).filter fun i => |v i-x| < ε).card ≤ (ranks r).card

def close (v : ℤ → ℝ) (δ : ℝ) (a : ℤ × ℤ) : Prop := |v a.2 - v a.1| < δ

theorem Diffuse.uniform (h : Diffuse v) (hv : ∀ i, |v i| ≤ 1) (q : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ r in atTop, ∀ i : ℤ,
      q*((ranks r).filter fun j => |v j-v i| < δ).card ≤ (ranks r).card := by
  choose ε hε ht using fun x => h x q
  have hc : IsCompact (Set.Icc (-1:ℝ) 1) := isCompact_Icc
  obtain ⟨S,_,hS⟩ := hc.elim_nhds_subcover (fun x => ball x (ε x/2))
    (fun x _ => ball_mem_nhds _ (half_pos (hε x)))
  have hn : S.Nonempty := by
    obtain ⟨x,hx,_⟩ := Set.mem_iUnion₂.mp (hS (show (0:ℝ) ∈ Set.Icc (-1:ℝ) 1 by simp))
    exact ⟨x,hx⟩
  let δ := S.inf' hn (fun x => ε x/2)
  have hd : 0 < δ := (lt_inf'_iff hn).mpr (fun x _ => half_pos (hε x))
  refine ⟨δ,hd,?_⟩
  filter_upwards [(eventually_all_finset S).mpr (fun x _ => ht x)] with r hr i
  obtain ⟨x,hx,hi⟩ := Set.mem_iUnion₂.mp (hS (abs_le.mp (hv i)))
  rw [mem_ball,Real.dist_eq] at hi
  apply le_trans _ (hr x hx)
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro j hj
  obtain ⟨hj,hji⟩ := mem_filter.mp hj
  refine mem_filter.mpr ⟨hj,?_⟩
  have he : δ ≤ ε x/2 := inf'_le (fun x => ε x/2) hx
  linarith only [hi,he,hji,abs_sub_le (v j) (v i) x]

theorem Diffuse.few_pairs (h : Diffuse v) (hv : ∀ i, |v i| ≤ 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ r in atTop,
      2*(((ranks r) ×ˢ (ranks r)).filter (close v δ)).card ≤ r^2 := by
  obtain ⟨δ,hd,ht⟩ := h.uniform hv 18
  refine ⟨δ,hd,?_⟩
  filter_upwards [ht,eventually_ge_atTop 1] with r hr hn
  have he : (((ranks r) ×ˢ (ranks r)).filter (close v δ)).card =
      ∑ i ∈ ranks r, ((ranks r).filter fun j => |v j-v i| < δ).card := by
    simp only [card_filter,sum_product,close]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    by_cases hn : |v j - v i| < δ <;> simp [hn]
  have hs := sum_le_sum (s:=ranks r) (fun i _ => hr i)
  rw [← mul_sum,← he,sum_const,smul_eq_mul] at hs
  have hb : (ranks r).card ≤ 3*r := by rw [ranks_card]; omega
  linarith only [hs,Nat.mul_le_mul hb hb]

end Directions.LatticeGap
