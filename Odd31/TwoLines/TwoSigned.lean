/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Geometry.CriticalModels
public import Critical31.Geometry.CriticalGeom

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

open Complex

variable {P Q R : Finset ℂ} {o o' a b x y z : ℂ} {F G : PlaneMap}

namespace TwoLine

variable {X Y Z L M : Finset ℂ} {p q u v w : ℂ} {A B D E H R' : Finset ℝ} {r s i j k m n : ℕ} {t a' b' c d e : ℝ}

/-- Saturation under reflection in the origin. -/
def reflect (A : Finset ℝ) := A ∪ A.image Neg.neg
def gap (A : Finset ℝ) := (reflect A \ A).card
def paired (A : Finset ℝ) := ∃ a∈A, -a∈A
def NZ (A : Finset ℝ) := (0:ℝ) ∉ A

@[simp] theorem mem_reflect : t∈reflect A ↔ t∈A ∨ -t∈A := by simp [reflect,neg_eq_iff_eq_neg]

theorem sub_reflect (A : Finset ℝ) : A ⊆ reflect A := subset_union_left ..

theorem reflect_neg (ht : t∈reflect A) : -t∈reflect A := by
  simpa only [mem_reflect,neg_neg,or_comm] using ht

theorem reflect_card (A : Finset ℝ) : (reflect A).card = A.card+gap A := by
  have := card_sdiff_add_card_eq_card (sub_reflect A)
  unfold gap
  omega

theorem gap_zero : gap A=0 ↔ reflect A=A := by
  rw [gap,card_eq_zero,sdiff_eq_empty_iff_subset]
  exact ⟨fun h => Subset.antisymm h (sub_reflect _),fun he => he.le⟩

theorem NZ.ne (h : NZ A) (ht : t∈A) : t≠0 := fun he => h (he ▸ ht)

theorem NZ.reflect_nonzero (h : NZ A) : NZ (reflect A) := by simpa [NZ] using h

theorem gap_full (h : ¬ paired A) : gap A=A.card := by
  have hd : Disjoint A (A.image Neg.neg) := by
    apply disjoint_left.mpr
    intro x hx hh
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hh
    exact h ⟨y,hy,hx⟩
  have he := reflect_card A
  rw [reflect,card_union_of_disjoint hd,card_image_of_injective _ neg_injective] at he
  omega

structure Signed (A B D : Finset ℝ) : Prop where
  num : A.Nonempty
  den : B.Nonempty
  nz : NZ A
  nz' : NZ B
  hit : ∀ x∈A, ∀ y∈B, x/y∈D

namespace Signed

theorem flip (h : Signed A B D) : Signed B A (D.image Inv.inv) := by
  refine ⟨h.den,h.num,h.nz',h.nz,?_⟩
  intro x hx y hy
  exact mem_image.mpr ⟨_,h.hit _ hy _ hx,inv_div ..⟩

theorem middle (h : Signed A B D) {y:ℝ} (hy : y∈B) (hy' : -y∈B) :
    (reflect A).image (·/y) ⊆ D := by
  apply image_subset_iff.mpr
  intro t ht
  rcases mem_reflect.mp ht with ht|ht
  · exact h.hit _ ht _ hy
  simpa only [neg_div_neg_eq] using h.hit _ ht _ hy'

theorem pick (h : Signed A B D) :
    ∃ u∈A, ∃ v∈A, ∀ t∈reflect A, |u|≤|t| ∧ |t|≤|v| := by
  obtain ⟨u,hu,hmin⟩ := exists_min_image A abs h.num
  obtain ⟨v,hv,hmax⟩ := exists_max_image A abs h.num
  refine ⟨u,hu,v,hv,?_⟩
  intro t ht
  rcases mem_reflect.mp ht with ht|ht
  · exact ⟨hmin _ ht,hmax _ ht⟩
  simpa only [abs_neg] using And.intro (hmin _ ht) (hmax _ ht)

end Signed

end TwoLine


end Directions.Critical
