module

public import Directions.Reduction.BandGapSelect

/-!
# Charge enlarged, possibly overlapping direction neighborhoods
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions

namespace BandGap

variable {α : Type*} [PseudoMetricSpace α] {T W D : Finset α} {x y : α} {r s : ℝ}

variable {ε b d y : ℝ} {H L : ℕ}

/-- The gain from replacing single-direction matchings by a group.
Here `b` is the label count, `d` the count in the enlarged ball and `y`
the number of far points assigned to the group. -/
theorem gain (he : 0 ≤ ε) (he' : ε ≤ 1 / 2) (hb : 1 ≤ b)
    (hd : d ≤ (1 + ε) * b) (hy : (1 - ε) * (y + 2) ≤ d + 1) :
    (d + 1) / (1 - ε) + y ≤ (2 + 12 * ε) * b := by
  rw [← le_sub_iff_add_le, div_le_iff₀ (by linarith : 0 < 1-ε)]
  have h1 := mul_le_mul_of_nonneg_left hb he
  have h2 := mul_le_mul_of_nonneg_left he' (show 0 ≤ ε*b by
    exact mul_nonneg he (le_trans zero_le_one hb))
  linarith

def cost (D T : Finset α) (r s ε : ℝ) : ℝ :=
  2 * ((D \ used D T r).card : ℝ) +
    ∑ x ∈ T, ((node D s x).card + 1 : ℝ) / (1 - ε)

theorem charge (he : 0 ≤ ε) (he' : ε ≤ 1 / 2)
    (hg : ∀ x ∈ T, x ∈ part D T r x ∧
       ((node D s x).card : ℝ) ≤ (1 + ε) * (part D T r x).card)
    (hy : ∀ x ∈ T, (1 - ε) * ((W ∩ part D T r x).card + 2 : ℝ) ≤
       (node D s x).card + 1) :
    cost D T r s ε + (W.card : ℝ) ≤ (2 + 12 * ε) * D.card + (W \ used D T r).card := by
  have hs : ∑ x ∈ T, (((node D s x).card + 1 : ℝ) / (1 - ε) + (W ∩ part D T r x).card)
      ≤ ∑ x ∈ T, (2 + 12 * ε) * ((part D T r x).card : ℝ) := by
    refine sum_le_sum fun x hx => gain he he' ?_ (hg x hx).2 (hy x hx)
    exact_mod_cast card_pos.mpr ⟨x,(hg x hx).1⟩
  rw [sum_add_distrib, ← mul_sum, ← Nat.cast_sum, ← Nat.cast_sum, ← used_card,
      ← used_inter_card] at hs
  have hw : ((W \ used D T r).card : ℝ) + (W ∩ used D T r).card = W.card := by
    exact_mod_cast card_sdiff_add_card_inter W (used D T r)
  have hd : ((D \ used D T r).card : ℝ) + (used D T r).card = D.card := by
    exact_mod_cast card_sdiff_add_card_eq_card (used_sub D T r)
  unfold cost
  have hex := mul_nonneg he (show 0 ≤ ((D \ used D T r).card : ℝ) by positivity)
  linarith [congrArg (fun t : ℝ => ε * t) hd]

/-- Select groups on one of H scales, with a quantitative cost bound
assuming the separated strip estimate on each selected group. -/
theorem select_charge {radius : ℕ → ℝ} {k : ℝ}
    (hw : W ⊆ D) (hH : 0 < H) (he : 0 < ε) (he' : ε ≤ 1 / 2) (hk : 0 < k)
    (hr : ∀ j, 0 ≤ radius j) (ha : Antitone radius)
    (hsize : (D.card : ℝ) ≤ (1 + ε) ^ L * k)
    (hdense : ∀ x ∈ W, k ≤ (node D (radius H) x).card) :
    ∃ j < H, ∃ T ⊆ W, Apart T (radius (j+1)) ∧
      (∀ x ∈ T, x ∈ part D T (radius (j+1)) x ∧
        k ≤ (part D T (radius (j+1)) x).card ∧
        ((node D (radius j) x).card : ℝ) ≤
          (1 + ε) * (part D T (radius (j+1)) x).card) ∧
      ((∀ x ∈ T, (1 - ε) * ((W ∩ part D T (radius (j+1)) x).card + 2 : ℝ) ≤
          (node D (radius j) x).card + 1) →
        cost D T (radius (j+1)) (radius j) ε + W.card ≤
          (2 + 12 * ε) * D.card + (W.card : ℝ) * L / H) := by
  obtain ⟨j,hj,T,ht,ha',hmiss,hg⟩ := select hw hH (show 1 < 1 + ε by linarith)
    hk hr ha hsize hdense
  refine ⟨j,hj,T,ht,ha',hg,?_⟩
  intro hy
  have hq := charge he.le he'
    (fun x hx => ⟨(hg x hx).1,(hg x hx).2.2⟩) hy
  apply le_trans hq
  apply add_le_add_right
  rw [le_div_iff₀ (by positivity : (0:ℝ) < H)]
  exact_mod_cast hmiss

end BandGap

end Directions
