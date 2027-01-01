/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Simplex.SimplexBound

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Simplex
open Real
open scoped Pointwise
variable {d k n m : ℕ} {x y z h : ℝ}

/-- Decompose finitely many nonnegative heights into common threshold
increments. No integral or ordering of the underlying points is needed. -/
theorem layer_weights (T : Finset ℝ) (hT : ∀ t ∈ T, 0 ≤ t) :
    ∃ μ : ℝ → ℝ, (∀ t ∈ T, 0 ≤ μ t) ∧
    ∀ x ∈ T, (∑ t ∈ T, if t ≤ x then μ t else 0) = x := by
  induction T using Finset.induction_on_max with
  | empty => exact ⟨fun _ => 0, by simp, by simp⟩
  | insert a T ht ih =>
    have ha := hT a (mem_insert_self _ _)
    have hna : a ∉ T := fun hm => (ht a hm).false
    obtain ⟨μ, hμ, hsum⟩ := ih (fun t h => hT t (mem_insert_of_mem h))
    have htotal : (∑ t ∈ T, μ t) ≤ a := by
      by_cases hn : T.Nonempty
      · have hu := hsum (T.max' hn) (T.max'_mem hn)
        have he : (∑ t ∈ T, μ t) = T.max' hn := by
          refine Eq.trans ?_ hu
          exact sum_congr rfl fun t h => (ite_eq_left (T.le_max' t h)).symm
        exact he.le.trans (ht _ (T.max'_mem hn)).le
      · simpa [not_nonempty_iff_eq_empty.mp hn]
    let ν := fun t => if t = a then a - ∑ s ∈ T, μ s else μ t
    have hn : ∀ t ∈ T, ν t = μ t := fun t hm => ite_eq_right (ht t hm).ne
    refine ⟨ν, ?_, ?_⟩
    · intro t h
      rcases mem_insert.mp h with rfl | hm
      · simpa [ν] using sub_nonneg.mpr htotal
      · rw [hn t hm]
        exact hμ t hm
    · intro x hx
      rw [sum_insert hna]
      rcases mem_insert.mp hx with rfl | hm
      · have hh : (∑ t ∈ T, if t ≤ x then ν t else 0) = ∑ t ∈ T, μ t :=
          sum_congr rfl fun t h => by rw [ite_eq_left (ht t h).le, hn t h]
        rw [hh]
        simp [ν]
      · rw [ite_eq_right (ht x hm).not_ge, zero_add]
        exact (sum_congr rfl fun t h => by rw [hn t h]).trans (hsum x hm)

variable {α β : Type*} {U S : Finset α} {W : Finset β} {f : α → ℝ} {g : β → ℝ}

theorem layer_sum {T : Finset ℝ} {μ : ℝ → ℝ}
    (hμ : ∀ x ∈ T, (∑ t ∈ T, if t ≤ x then μ t else 0) = x)
    (hf : ∀ a ∈ U, f a ∈ T) :
    (∑ a ∈ U, f a) = ∑ t ∈ T, μ t * ((U.filter fun a => t ≤ f a).card:ℝ) := by
  calc
    _ = ∑ a ∈ U, ∑ t ∈ T, if t ≤ f a then μ t else 0 :=
      sum_congr rfl fun a h => (hμ _ (hf a h)).symm
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro t _
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

variable [DecidableEq α]

/-- Any linear inequality on the sizes of sets closed under a relation
extends to a weighted inequality under the corresponding monotonicity. -/
theorem layer_linear {R : α → β → Prop} {a b c : ℝ}
    (hf : ∀ x ∈ U, 0 ≤ f x) (hg : ∀ z ∈ W, 0 ≤ g z)
    (hfg : ∀ x ∈ U, ∀ z, R x z → z ∈ W ∧ f x ≤ g z)
    (h : ∀ X ⊆ U, ∀ Y ⊆ W, (∀ x ∈ X, ∀ z, R x z → z ∈ Y) →
      a*((Y.card:ℝ) - X.card) ≥ b*((X∩S).card:ℝ) - c*X.card) :
    a*((∑ z ∈ W, g z) - ∑ x ∈ U, f x) ≥ b*(∑ x ∈ U∩S, f x) - c*∑ x ∈ U, f x := by
  let T := U.image f ∪ W.image g
  have ht : ∀ t ∈ T, 0 ≤ t := by
    intro t ht
    rcases mem_union.mp ht with h | h
    · obtain ⟨x, hx, rfl⟩ := mem_image.mp h
      exact hf x hx
    · obtain ⟨z, hz, rfl⟩ := mem_image.mp h
      exact hg z hz
  obtain ⟨μ, hμ, hs⟩ := layer_weights T ht
  have hf' : ∀ x ∈ U, f x ∈ T := fun x h => mem_union_left _ (mem_image_of_mem _ h)
  have hg' : ∀ z ∈ W, g z ∈ T := fun z h => mem_union_right _ (mem_image_of_mem _ h)
  have hi' : ∀ x ∈ U∩S, f x ∈ T := fun x h => hf' x (mem_inter.mp h).1
  rw [layer_sum hs hg', layer_sum hs hf', layer_sum hs hi', ← sum_sub_distrib,
    mul_sum, mul_sum, mul_sum, ← sum_sub_distrib]
  apply sum_le_sum
  intro t ht
  let X := U.filter fun x => t ≤ f x
  let Y := W.filter fun z => t ≤ g z
  have hxy : ∀ x ∈ X, ∀ z, R x z → z ∈ Y := by
    intro x hx z hz
    obtain ⟨hu, hh⟩ := mem_filter.mp hx
    obtain ⟨hw, hle⟩ := hfg x hu z hz
    exact mem_filter.mpr ⟨hw, hh.trans hle⟩
  have he : (U∩S).filter (fun x => t ≤ f x) = X ∩ S := by
    ext
    simp [X, and_assoc, and_comm]
  rw [he]
  have h' := mul_le_mul_of_nonneg_left
    (h X (filter_subset _ _) Y (filter_subset _ _) hxy) (hμ t ht)
  change b*(μ t*((X∩S).card:ℝ))-c*(μ t*X.card) ≤
    a*(μ t*(Y.card:ℝ)-μ t*X.card)
  linarith only [h']

end Simplex

end ComplexGap


end Directions.Critical
