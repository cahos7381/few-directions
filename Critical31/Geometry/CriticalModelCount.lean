/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Geometry.CriticalIdentify

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Cardinality and symmetry of the explicit finite sets. -/

open Complex
variable {P Q : Finset ℂ} {o p q u v w z : ℂ} {F : PlaneMap}
  {A B D E : Finset ℝ} {x y t s a b c d e : ℝ} {i j k m n r : ℕ}

theorem neg_doubled (hp : p ∈ doubled P) : -p ∈ doubled P := by
  rcases mem_insert.mp hp with rfl|hh
  · simp [doubled]
  apply mem_insert_of_mem
  rcases mem_union.mp hh with hh|hh
  · exact mem_union_right _ (mem_image_of_mem _ hh)
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hh
  exact mem_union_left _ (by simpa)

theorem origin_model (A : Finset ℝ) (Q : Finset ℂ) : 0 ∈ model A Q :=
  mem_insert_self ..

theorem arm_mem (Q : Finset ℂ) (hx : x ∈ A) : x • (1:ℂ) ∈ model A Q :=
  mem_model.mpr (Or.inr (Or.inl ⟨x,hx,rfl⟩))

theorem outer_mem (A : Finset ℝ) (hz : z ∈ Q) : z ∈ model A Q :=
  mem_model.mpr (Or.inr (Or.inr (Or.inr (Or.inl hz))))

theorem arm_card (A : Finset ℝ) : (arm A).card = A.card :=
  card_image_of_injective _ (fun _ _ h => (smul_left_inj (show (1:ℂ) ≠ 0 from one_ne_zero)).mp h)

theorem shaft_card (B : Finset ℝ) : (shaft B).card = B.card :=
  card_image_of_injective _ (fun _ _ h => (smul_left_inj I_ne_zero).mp h)

theorem model_card (hA : Pos A) (hQ : ∀ z ∈ Q, 0 < z.im) :
    (model A Q).card = 2 * (A.card + Q.card) + 1 := by
  let S := arm A ∪ Q
  have he : Disjoint (arm A) Q := by
    apply disjoint_left.mpr
    intro p hp hq
    obtain ⟨x,_,rfl⟩ := mem_image.mp hp
    have := hQ _ hq
    simp at this
  have hs (p : ℂ) (hp : p ∈ S) : 0 < p.im ∨ (p.im = 0 ∧ 0 < p.re) := by
    rcases mem_union.mp hp with hp|hp
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
      simp [hA _ hx]
    exact Or.inl (hQ _ hp)
  have hn : 0 ∉ S := by intro h; have := hs _ h; simp at this
  have ht : 0 ∉ S ∪ S.image Neg.neg := by simp [hn]
  have hd : Disjoint S (S.image Neg.neg) := by
    apply disjoint_left.mpr
    intro p hp hh
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hh
    have h₁ := hs _ hp
    have h₂ := hs _ hq
    rw [neg_re,neg_im] at h₁
    rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂ <;> linarith
  change (insert 0 (S ∪ S.image Neg.neg)).card = _
  rw [card_insert_of_notMem ht,card_union_of_disjoint hd,card_image_of_injective _ neg_injective,
    ←two_mul]
  unfold S
  rw [card_union_of_disjoint he,arm_card]

theorem model_noncol {z w : ℂ} (hz : z ∈ P) (hw : w ∈ P) (ho : 0 ∈ P) (hd : det z w ≠ 0) :
    ¬Collinear ℝ (P : Set ℂ) := by
  have hz' : (0:ℂ) ≠ z := by rintro rfl;exact hd (by simp [det])
  have hw' : (0:ℂ) ≠ w := by rintro rfl;exact hd (by simp [det])
  intro hc
  have ht := (collinear_iff_turn hz' hw').mp (hc.subset
    (Set.insert_subset ho (Set.insert_subset hz (Set.singleton_subset_iff.mpr hw))))
  exact hd (by simpa [turn] using ht)

theorem positive_shaft (hB : Pos B) : ∀ z ∈ shaft B, 0 < z.im := by
  intro z hz
  obtain ⟨b,hb,rfl⟩ := mem_shaft.mp hz
  simpa using hB _ hb

theorem positive_row (r : ℕ) : ∀ z ∈ row r, 0 < z.im := by
  intro z hz
  obtain ⟨i,_,rfl⟩ := mem_image.mp hz
  exact zero_lt_one

theorem axes_card (hA : Pos A) (hB : Pos B) :
    (axesModel A B).card = 2*(A.card+B.card) + 1 := by
  rw [axesModel,model_card hA (positive_shaft hB),shaft_card]

theorem rows_card (r m n : ℕ) :
    (rowModel r m n).card = 2*(m+n+r) + 1 := by
  rw [rowModel,model_card (Pos.halves m n) (positive_row r),halves_card,row_card]

theorem critical_of_image (he : P.image F = Q) (h : Critical Q) : Critical P := by
  have hi := h.affine_critical F.symm
  rw [←he,image_affine_symm] at hi
  exact hi

end Directions.Critical
