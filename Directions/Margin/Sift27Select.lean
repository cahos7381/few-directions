module

public import Directions.Margin.Sift27Power

/-!
# A common regular scale on most labels of a single row
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions.BandGap.Sift

variable {D W : Finset ℂ} {a H L : ℕ} {k q : ℝ}

/-- A code ball containing at least two labels and expanding slowly at the next scale. -/
structure Good (D : Finset ℂ) (a : ℕ) (q r : ℝ) (d : ℂ) : Prop where
  mem : d ∈ D
  two : 2 ≤ (node D r d).card
  grow : ((node D (r/q) d).card : ℝ) ≤ (1 + (a:ℝ)⁻¹) * (node D r d).card

theorem select_row (D W : Finset ℂ) (f : ℂ → ℂ)
    (ha : 2 ≤ a) (hL : 0 < L) (hq : 0 < q) (hu : q ≤ 1)
    (hk : 2 ≤ k) (hsize : (D.card : ℝ) ≤ (1 + (a:ℝ)⁻¹)^L * k)
    (hf : ∀ x ∈ W, f x ∈ D)
    (hdense : ∀ x ∈ W, k ≤ (node D (q^(a*L)) (f x)).card) :
    ∃ r : ℝ, q^(a*L) ≤ r ∧ r ≤ q ∧ ∃ Y ⊆ W, (W \ Y).card * a ≤ W.card ∧
      ∀ x ∈ Y, Good D a q r (f x) := by
  let ρ := 1 + (a:ℝ)⁻¹
  have hρ : 1 < ρ := lt_add_of_pos_right _ (inverse_bounds ha).1
  let u := fun x => sizeAt D (fun i => q^i) (f x)
  have hm (x) : Antitone (u x) := size_anti D
    (fun _ _ h => pow_le_pow_of_le_one hq.le hu h) (f x)
  have hs (x) (_ : x ∈ W) : u x 0 ≤ ρ^L * k :=
    (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans hsize
  have hpos : 0 < a := by omega
  obtain ⟨j,hj,hb⟩ := poor_pick W u (L:=L) (Nat.mul_pos hpos hL)
    hρ (show 0 < k by linarith) (fun x _ => hm x) hs hdense
  let B := poor W u ρ j
  have hb' : B ⊆ W := filter_subset _ _
  refine ⟨q^(j+1),pow_le_pow_of_le_one hq.le hu (Nat.succ_le_of_lt hj),?_,
    W \ B,sdiff_subset,?_,?_⟩
  · exact (pow_le_pow_of_le_one hq.le hu (Nat.succ_pos j)).trans_eq (pow_one _)
  · rw [Finset.sdiff_sdiff_eq_self hb']
    exact Nat.le_of_mul_le_mul_right (by rw [mul_assoc]; exact hb) hL
  · intro x hx
    obtain ⟨hxw,hxn⟩ := mem_sdiff.mp hx
    have h₁ := (hdense x hxw).trans (hm x (Nat.succ_le_of_lt hj))
    have h₂ : u x j ≤ ρ * u x (j+1) :=
      le_of_not_gt (fun h => hxn (mem_filter.mpr ⟨hxw,h⟩))
    refine ⟨hf x hxw,?_,?_⟩
    · exact_mod_cast (show (2:ℝ) ≤ (node D (q^(j+1)) (f x)).card from hk.trans h₁)
    · rw [pow_succ,mul_div_cancel_right₀ _ hq.ne']
      exact h₂

end Directions.BandGap.Sift
