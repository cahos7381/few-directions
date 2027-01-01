/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.FreeHeightRealize

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Levels.Free

open Label

namespace Heights

/-! Distinct ordered height differences cannot be rational multiples,
except for reversing both endpoints. -/

variable {d : ℕ} {q : Fin d → ℂ}

def other (q : Fin d → ℂ) (i : Fin d) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ (q '' {j | j≠i})

theorem Positive.outside (h : Positive q) (i : Fin d) : ordinate q (some i)∉other q i := by
  have ht : Transcendental (other q i) (q i) :=
    IntermediateField.transcendental_adjoin_iff.mpr
      (h.independent.transcendental_adjoin (by simp))
  intro hx
  have hu : q i∈other q i := by simpa [ordinate] using inv_mem hx
  exact ht (isAlgebraic_algebraMap (⟨q i,hu⟩ : other q i))

theorem inside (q : Fin d → ℂ) {i : Fin d} {l : Option (Fin d)} (hl : some i≠l) :
    ordinate q l∈other q i := by
  cases l with
  | none => exact one_mem _
  | some j =>
    exact inv_mem (IntermediateField.subset_adjoin _ _
      (Set.mem_image_of_mem _ (show j∈{t | t≠i} from fun h => hl (congrArg some h.symm))))

variable {i j k l : Option (Fin d)} {a b : ℚ}

theorem Positive.incident (h : Positive q) (hi : i≠j) (ha : a≠0)
    (he : (ordinate q i-ordinate q j)*(a:ℂ)=(ordinate q k-ordinate q l)*(b:ℂ)) :
    i=none ∨ i=k ∨ i=l := by
  cases i with
  | none => exact Or.inl rfl
  | some t =>
    by_contra! hu
    apply h.outside t
    have hh : ordinate q (some t)=(ordinate q k-ordinate q l)*(b:ℂ)/(a:ℂ)+ordinate q j := by
      rw [←he,mul_div_cancel_right₀ _ (by exact_mod_cast ha),sub_add_cancel]
    rw [hh]
    exact add_mem (div_mem (mul_mem (sub_mem (inside q hu.2.1) (inside q hu.2.2))
      (SubfieldClass.ratCast_mem _ _)) (SubfieldClass.ratCast_mem _ _)) (inside q hi)

theorem Positive.parallel (h : Positive q) (hi : i≠j) (hk : k≠l) (ha : a≠0) (hb : b≠0)
    (he : (ordinate q i-ordinate q j)*(a:ℂ)=(ordinate q k-ordinate q l)*(b:ℂ)) :
    (i=k ∧ j=l) ∨ (i=l ∧ j=k) := by
  have he' : (ordinate q j-ordinate q i)*(a:ℂ)=(ordinate q l-ordinate q k)*(b:ℂ) := by
    rw [←neg_sub (ordinate q i),←neg_sub (ordinate q k),neg_mul,neg_mul,he]
  have h₁ := h.incident hi ha he
  have h₂ := h.incident hi.symm ha he'
  have h₃ := h.incident hk hb he.symm
  have h₄ := h.incident hk.symm hb he'.symm
  grind

end Heights

end Directions.Critical.ComplexGap.Levels.Free
