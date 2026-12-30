/-
Few Directions Project. Apache-2.0.
-/
module

public import Fourteen.LabelSet

/-!
# A uniform equivalence for both counts
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Fourteen


open Complex _root_.Fourteen.Torsion Chord

namespace Count

variable {gal : Bool} {i j : Fin 5} {S T : Finset ℕ} {w : ℂ} {X Y Z : Finset ℂ}

def Rel (gal : Bool) (X Y : Finset ℂ) : Prop :=
  ∃ σ : ℂ ≃+* ℂ, (gal = true ∨ σ = RingEquiv.refl ℂ) ∧ Projective (X.image σ) Y

theorem plain : Rel false X Y ↔ Projective X Y := by
  simp [Rel]

theorem semi : Rel true X Y ↔ Semilinear X Y := by simp [Rel,Semilinear]

theorem Rel.of_projective (hx : Projective X Y) : Rel gal X Y :=
  ⟨RingEquiv.refl ℂ,Or.inr rfl,by simpa using hx⟩

theorem Rel.refl (gal : Bool) (X : Finset ℂ) : Rel gal X X := of_projective (Projective.refl _)

theorem Rel.symm (hx : Rel gal X Y) : Rel gal Y X := by
  obtain ⟨σ,hσ,he⟩ := hx
  refine ⟨σ.symm,hσ.imp_right (by rintro rfl; rfl),?_⟩
  simpa [image_image,Function.comp_def] using he.symm.map σ.symm

theorem Rel.trans (hx : Rel gal X Y) (hy : Rel gal Y Z) : Rel gal X Z := by
  obtain ⟨σ,hσ,he⟩ := hx
  obtain ⟨τ,hτ,hf⟩ := hy
  refine ⟨σ.trans τ,?_,?_⟩
  · rcases hσ with hσ|rfl
    · exact .inl hσ
    rcases hτ with hτ|rfl
    · exact .inl hτ
    exact .inr rfl
  have h₁ := (he.map τ).trans hf
  rw [image_image] at h₁
  exact h₁

def rows (gal : Bool) : Finset (Fin 5) := if gal then {0,1} else univ

theorem Rel.extend (hs : X ⊆ model w i) (ht : Y ⊆ model w j)
    (hw : IsPrimitiveRoot w 60) (hc : 10 ≤ X.card) (he : Rel gal X Y) :
    Rel gal (model w i) (model w j) := by
  obtain ⟨σ,hσ,h⟩ := he
  have h₁ := image_mono (⇑σ) hs
  have h₂ : Extremal ((model w i).image σ) := by
    rw [map_model]
    exact model_extremal (map_primitive hw σ) i
  exact ⟨σ,hσ,retained_extension h₂ (model_extremal hw j)
    h₁ ht (by rwa [card_image_of_injective _ σ.injective]) h⟩

theorem rows_eq (hw : IsPrimitiveRoot w 60) (hi : i ∈ rows gal)
    (hj : j ∈ rows gal) (he : Rel gal (model w i) (model w j)) : i=j := by
  cases gal
  · exact (projective_iff hw).mp (plain.mp he)
  have ht := (semilinear_iff hw).mp (semi.mp he)
  simp [rows] at hi hj
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> simp_all

theorem chart (hw : IsPrimitiveRoot w 60) (gal : Bool) (hx : Extremal X) :
    ∃ i ∈ rows gal, Rel gal X (model w i) := by
  cases gal
  · obtain ⟨i,hi,_⟩ := (five_classes hw).2.2 X hx
    exact ⟨i,by simp [rows],plain.mpr hi⟩
  rcases (two_orbits hw).2 X hx with h|h
  · exact ⟨0,by simp [rows],semi.mpr h⟩
  exact ⟨1,by simp [rows],semi.mpr h⟩

end Count

end Fourteen
