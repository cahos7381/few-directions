/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.RealTower.TowerPlane

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! The three affine images account for all but two directions. -/

namespace Boundary

namespace Tower

open Complex

variable {q t : ℝ} {A : Finset ℝ} {z w : ℂ} {r : ℕ}

def labels (q : ℝ) (A : Finset ℝ) : Finset ℝ :=
  A ∪ A.image (· + 1) ∪ A.image (q * ·)

theorem mem_labels : t ∈ labels q A ↔
    t ∈ A ∨ (∃ a∈A, a+1=t) ∨ ∃ a∈A, q*a=t := by
  simp only [labels,mem_union,mem_image,or_assoc]

theorem labels_card (ha : (A.image (· + 1) \ A).card ≤ r)
    (hb : (A.image (q * ·) \ A).card ≤ r) : (labels q A).card ≤ A.card + 2*r := by
  let X := A.image (· + 1) \ A
  let Y := A.image (q * ·) \ A
  have hs : labels q A ⊆ (A ∪ X) ∪ Y := by
    intro x hx
    by_cases hx' : x∈A
    · exact mem_union_left _ (mem_union_left _ hx')
    rw [labels,mem_union,mem_union] at hx
    rcases hx with (h|h)|h
    · exact (hx' h).elim
    · exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨h,hx'⟩))
    exact mem_union_right _ (mem_sdiff.mpr ⟨h,hx'⟩)
  calc
    _ ≤ ((A ∪ X) ∪ Y).card := card_le_card hs
    _ ≤ (A ∪ X).card + Y.card := card_union_le _ _
    _ ≤ A.card + X.card + Y.card := Nat.add_le_add_right (card_union_le _ _) _
    _ ≤ A.card + r + r := Nat.add_le_add (Nat.add_le_add_left ha _) hb
    _ = _ := by omega

def extra (q : ℝ) := -angle (I-1-apex q)

theorem neg_swap (z w : ℂ) : -angle (z-w) = -angle (w-z) := by
  rw [←neg_sub z w]
  simp only [angle,neg_re,neg_im,neg_div_neg_eq]

theorem cross_angle (q : ℝ) (hz : z=I ∨ z=I-1 ∨ z=apex q) (ht : t∈A) :
    -angle (z-(t:ℂ)) ∈ labels q A := by
  apply mem_labels.mpr
  rcases hz with rfl|rfl|rfl
  · exact Or.inl (by simpa [angle] using ht)
  · exact Or.inr (Or.inl ⟨t,ht,by simp [angle]⟩)
  exact Or.inr (Or.inr ⟨t,ht,by simp [angle]; ring⟩)

theorem triangle_angle (q : ℝ) (h₀ : (0:ℝ)∈A)
    (hz : z=I ∨ z=I-1 ∨ z=apex q) (hw : w=I ∨ w=I-1 ∨ w=apex q)
    (hn : z.im ≠ w.im) : -angle (z-w) ∈ insert (extra q) (labels q A) := by
  have h : (0:ℝ) ∈ labels q A := mem_labels.mpr (Or.inl h₀)
  rcases hz with rfl|rfl|rfl <;> rcases hw with rfl|rfl|rfl
  · exact (hn rfl).elim
  · simp at hn
  · simp [angle,h]
  · simp at hn
  · exact (hn rfl).elim
  · exact mem_insert_self _ _
  · simp [angle,h]
  · rw [neg_swap]
    exact mem_insert_self _ _
  exact (hn rfl).elim

theorem split_plane (hz : z ∈ plane q A) :
    (z=I ∨ z=I-1 ∨ z=apex q) ∨ ∃ a∈A,(a:ℂ)=z := by
  simpa only [or_assoc] using mem_plane.mp hz

theorem angles_upper (q : ℝ) (h₀ : (0:ℝ)∈A) :
    (angles (plane q A)).image Neg.neg ⊆ insert (extra q) (labels q A) := by
  intro t ht
  obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
  obtain ⟨z,hz,w,hw,hn,rfl⟩ := mem_angles.mp hu
  rcases split_plane hz with hz|⟨a,ha,rfl⟩ <;> rcases split_plane hw with hw|⟨b,hb,rfl⟩
  · exact triangle_angle q h₀ hz hw hn
  · exact mem_insert_of_mem (cross_angle q hz hb)
  · rw [neg_swap]
    exact mem_insert_of_mem (cross_angle q hw ha)
  exact (hn rfl).elim

theorem direction_bound (h₀ : (0:ℝ)∈A) (h₁ : (1:ℝ)∈A)
    (ha : (A.image (· + 1) \ A).card ≤ r) (hb : (A.image (q * ·) \ A).card ≤ r) :
    (lines (plane q A)).card ≤ A.card + 2 + 2*r := by
  have hm : code 1 ∈ codes (plane q A) := by
    simpa using code_sub_mem (horizontal q h₁) (horizontal q h₀) (by simp)
  have hu := (card_le_card (angles_upper q h₀)).trans (card_insert_le _ _)
  rw [card_image_of_injective _ neg_injective] at hu
  have hv := labels_card ha hb
  rw [←angles_exact hm]
  omega

end Tower

end Boundary

end Directions.Critical
