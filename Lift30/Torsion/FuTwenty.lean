/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Torsion.FuBlocks

/-!
# Twenty projective classes at size thirteen
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Fu

open Complex _root_.Directions.Torsion Chord
open scoped ComplexConjugate

variable {A B C : Finset ℂ} {w u v p q : ℂ} {F : Form} {h : ℕ} {i j : Fin 5}

variable {a b : Fin 4}

theorem rotated_erase (hu : u ≠ 0) (hv : v ∈ A) :
    Rotated (A.erase v) ((A.image (u*·)).erase (u*v)) := by
  have hi := mul_right_injective₀ hu
  refine Rotated.of_inclusion hu ?_ ?_
  · rw [card_erase_of_mem hv,card_erase_of_mem (mem_image_of_mem _ hv),
      card_image_of_injective _ hi]
  intro x hx
  obtain ⟨hn,hx⟩ := mem_erase.mp hx
  exact mem_erase.mpr ⟨hi.ne hn,mem_image_of_mem _ hx⟩

theorem Admissible13.representative (ha : Admissible13 A) (hw : IsPrimitiveRoot w 60) :
    ∃ i a, Projective A (deletion w i a) := by
  obtain ⟨B,hb,x,hx,rfl⟩ := ha.puncture
  obtain ⟨i,t,⟨h,hh,ht⟩,rfl⟩ := (extremal_iff hw).mp hb
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
  have hrot := rotated_erase (unit_ne (roots_unit hh ((mem_roots hh).mpr ht))) hz
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hz
  obtain ⟨a,he⟩ := in_block i k hk
  exact ⟨i,a,hrot.symm.follow ((deletion_block hw _ hk).mpr he).symm⟩

/-- The five source models each give four ordinary projective classes of
thirteen-element subsets. Every source with thirteen torsion images occurs. -/
theorem twenty_classes (hw : IsPrimitiveRoot w 60) :
    (∀ i a, Admissible13 (deletion w i a)) ∧
    (∀ i j a b, Projective (deletion w i a) (deletion w j b) ↔ i = j ∧ a = b) ∧
    ∀ A, Admissible13 A → ∃! d : Fin 5 × Fin 4, Projective A (deletion w d.1 d.2) := by
  refine ⟨deletion_admissible hw,fun _ _ _ _ => deletion_iff hw,?_⟩
  intro A ha
  obtain ⟨i,a,he⟩ := ha.representative hw
  refine ⟨(i,a),he,?_⟩
  rintro ⟨j,b⟩ hf
  exact Prod.ext ((deletion_iff hw).mp (hf.symm.trans he)).1
    ((deletion_iff hw).mp (hf.symm.trans he)).2

end Directions.BandGap.Lift.Fu
