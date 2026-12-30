/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Torsion.FuPins

/-!
# Testing projective equivalence of the deletions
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

theorem relates_iff (hw : IsPrimitiveRoot w 60) (hu : u ∈ model w i) :
    relates (model w i) u v ↔
       v = u ∨ v = u⁻¹ ∨ v = partner (radius w i) u ∨ v = (partner (radius w i) u)⁻¹ := by
  have j := action_chord hw i
  have l := action_inv hw i
  constructor
  · rintro ⟨f,hf,rfl⟩
    rcases (symmetries hw).mp hf with h|h|h|h
    · exact Or.inl (h _ hu)
    · exact Or.inr (Or.inl (h _ hu))
    · exact Or.inr (Or.inr (Or.inl (h _ hu)))
    exact Or.inr (Or.inr (Or.inr ((h _ hu).trans (j.commutes hw l u hu))))
  rintro (rfl|rfl|rfl|rfl)
  · exact ⟨id,(symmetries hw).mpr (Or.inl fun _ _ => rfl),rfl⟩
  · exact ⟨_,l,rfl⟩
  · exact ⟨_,j,rfl⟩
  exact ⟨_,l.comp j,rfl⟩

theorem phase_inv (hw : IsPrimitiveRoot w 60) {n : ℕ} (hn : n < 60) :
    (w^n)⁻¹ = w^((60-n)%60) := by
  apply mul_right_cancel₀ (pow_ne_zero n (hw.ne_zero (by decide)))
  rw [inv_mul_cancel₀ (pow_ne_zero n (hw.ne_zero (by decide))),phase_power hw,← pow_add,
    Nat.sub_add_cancel hn.le,hw.pow_eq_one]

def deletion (w : ℂ) (i : Fin 5) (a : Fin 4) := (model w i).erase (w^pin i a)

theorem deletion_admissible (hw : IsPrimitiveRoot w 60) (i : Fin 5) (a : Fin 4) :
    Admissible13 (deletion w i a) :=
  (model_extremal hw i).erase (pin_model w i a)

theorem deletion_block (hw : IsPrimitiveRoot w 60) (a : Fin 4) {k : ℕ} (hk : k ∈ labels i) :
    Projective (deletion w i a) ((model w i).erase (w^k)) ↔ k ∈ block i a := by
  have hp : pin i a < 60 := labels_range i _ (pin_mem i a)
  have hm : mate i a < 60 := Nat.mod_lt _ (by decide)
  have hh (n : ℕ) (hn : n < 60) : w^k = w^n ↔ k=n :=
    ⟨hw.pow_inj (labels_range _ _ hk) hn,congrArg _⟩
  rw [deletion,erase_projective (model_extremal hw i) (pin_model w i a)
        (mem_image_of_mem _ hk),relates_iff hw (pin_model w i a),mate_eq hw,phase_inv hw hp,
    phase_inv hw hm,hh _ hp,hh _ hm,hh _ (Nat.mod_lt _ (by decide)),hh _ (Nat.mod_lt _ (by decide))]
  simp only [block,mem_insert,mem_singleton]

theorem deletion_iff (hw : IsPrimitiveRoot w 60) :
    Projective (deletion w i a) (deletion w j b) ↔ i = j ∧ a = b := by
  constructor
  · intro he
    have e := erase_index hw (pin_model w i a) (pin_model w j b) he
    subst j
    exact ⟨rfl,pin_unique i a b ((deletion_block hw a (pin_mem i b)).mp he)⟩
  rintro ⟨rfl,rfl⟩
  exact Projective.refl _

end Directions.BandGap.Lift.Fu
