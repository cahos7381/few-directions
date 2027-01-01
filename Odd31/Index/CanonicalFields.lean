/-
Few Directions Project. Apache-2.0.
-/
module

public import Atlas31.SporadicCoordinates
public import Odd31.Index.FamilyKey
public import Directions.Arithmetic.Arithmetic28Wheel

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace FamilyKey

/-! Exact field-of-definition tests for the four normal forms. -/

open Arithmetic Complex

variable {K : IntermediateField ℚ ℝ} {P : Finset ℂ} {A B : Finset ℝ} {s m n : ℕ}

private theorem model_over (hA : ∀ x ∈ A, x ∈ K) (hP : ∀ z ∈ P, PointOver K z) :
    Over K (Critical.model A P) := by
  apply of_coordinates
  intro z hz
  rcases mem_model.mp hz with rfl|⟨a,ha,rfl⟩|⟨a,ha,rfl⟩|hm|hm
  · simp [PointOver]
  · simpa [PointOver] using hA a ha
  · simpa [PointOver] using hA a ha
  · exact hP _ hm
  simpa [PointOver] using hP _ hm

theorem axes_over (ha : 1 ∈ A) (hb : 1 ∈ B) :
    Over K (axesModel A B) ↔ (∀ x ∈ A, x ∈ K) ∧ ∀ y ∈ B, y ∈ K := by
  have hx (x : ℝ) (h : x ∈ A) : x • (1:ℂ) ∈ axesModel A B :=
    mem_model.mpr (Or.inr (Or.inl ⟨x,h,rfl⟩))
  have hy (y : ℝ) (h : y ∈ B) : y • I ∈ axesModel A B :=
    mem_model.mpr (Or.inr (Or.inr (Or.inr (Or.inl (mem_shaft.mpr ⟨y,h,rfl⟩)))))
  constructor
  · intro h
    have hc := (over_frame (mem_insert_self ..) (by simpa using hx _ ha)
      (Or.inl (by simpa using hy _ hb)) (P:=axesModel A B)).mp h
    exact ⟨fun x hs => by simpa using (hc _ (hx x hs)).1,
      fun y hs => by simpa using (hc _ (hy y hs)).2⟩
  rintro ⟨hA,hB⟩
  apply model_over hA
  intro z hz
  obtain ⟨y,hy,rfl⟩ := mem_shaft.mp hz
  simpa [PointOver] using hB y hy

theorem powers_over {q : ℝ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    Over K (axesModel (powers q m) (powers q n)) ↔ q ∈ K := by
  have hu (r : ℕ) (hr : 2 ≤ r) : 1 ∈ powers q r := mem_image.mpr ⟨0,mem_range.mpr
    (by omega),pow_zero _⟩
  rw [axes_over (hu _ hm) (hu _ hn)]
  constructor
  · intro h
    exact h.1 q (mem_image.mpr ⟨1,mem_range.mpr (by omega),pow_one _⟩)
  intro h
  constructor <;> intro x hx <;> obtain ⟨i,_,rfl⟩ := mem_image.mp hx <;>
    exact pow_mem h i

theorem row_over (K : IntermediateField ℚ ℝ) (r m n : ℕ) : Over K (rowModel r m n) := by
  apply model_over
  · intro x hx
    obtain ⟨j,hj⟩ := halves_int hx
    rw [show x=(j:ℝ)/2 by linarith]
    exact K.div_mem (K.intCast_mem _) (by norm_num)
  intro z hz
  obtain ⟨i,_,rfl⟩ := mem_image.mp hz
  exact ⟨K.natCast_mem _,K.one_mem⟩

theorem polygon_over (hs : 2 ≤ s) :
    Over K (insert 0 (roots (2*s))) ↔ Admissible K (2*s) := by
  have hm : 4 ≤ 2*s := by omega
  have hp : 0 < 2*s := by omega
  have he : Even (2*s) := ⟨s,by omega⟩
  constructor
  · intro h
    apply h.admissible (D:=roots (2*s)) (AffineEquiv.refl ℝ ℂ) hm
    · exact fun _ hx _ hy => mul_mem_roots hp hx hy
    · change codes ((insert (0:ℂ) (roots (2*s))).image id) ⊆ roots (2*s)
      rw [image_id]
      intro d hd
      obtain ⟨x,hx,y,hy,hxy,rfl⟩ := mem_codes.mp hd
      rcases mem_insert.mp hx with rfl|hx <;> rcases mem_insert.mp hy with rfl|hy
      · exact False.elim (hxy rfl)
      · rw [zero_sub,code_neg,code_unit (roots_unit hp hy),sq]
        exact mul_mem_roots hp hy hy
      · rw [sub_zero,code_unit (roots_unit hp hx),sq]
        exact mul_mem_roots hp hx hx
      rw [code_chord (roots_unit hp hx) (roots_unit hp hy) hxy,
        mem_roots hp,he.neg_pow,← mem_roots hp]
      exact mul_mem_roots hp hx hy
    rw [card_roots hp,(polygon_model hs).critical.exact_count,polygon_card hs]
    omega
  intro h
  obtain ⟨F,hF⟩ := h.chart
  refine HasCoordinates.over ⟨F,?_⟩
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  exact hF _ hx

def definedOver (K : IntermediateField ℚ ℝ) : FamilyKey → Prop
  | pencil A _ _ _ => ∀ x ∈ A, x ∈ K
  | cross q _ _ _ _ _ => q ∈ K
  | rows _ _ _ _ _ => True
  | polygon s _ => Admissible K (2*s)

theorem model_field (k : FamilyKey) : Over K k.model ↔ k.definedOver K := by
  cases k with
  | pencil A h₁ _ _ =>
    rw [model,definedOver,axes_over h₁ (mem_singleton_self _)]
    simp
  | cross q m n _ hm hn => exact powers_over hm (hm.trans hn)
  | rows r m n _ _ => exact iff_true_intro (row_over K r m n)
  | polygon s hs => exact polygon_over hs

theorem Realizes.field {k : FamilyKey} (h : k.Realizes P) :
    HasCoordinates K P ↔ k.definedOver K := by
  rw [←over_iff_coordinates h.critical.noncol]
  obtain ⟨F,he⟩ := h
  rw [←over_image_iff F,he,model_field]

end FamilyKey

end Directions.Critical
