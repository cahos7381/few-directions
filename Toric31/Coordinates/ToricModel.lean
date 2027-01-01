/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.ToricCoordinates
public import Facets31.Independent.FreeUpper

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Toric

open Label
variable {L : Finset ℂ} {d f : ℕ} {q : Fin d → ℂ} {B : Finset (Grid d)}


open Fibres Levels
variable {T : Finset Point} {p z w : Point} {A : Finset ℂ}
variable {k r : ℕ} {v : Fin r → ℂ} {κ a : ℝ}

def ratios (T : Finset Point) (p : Point) := T.image fun w => p.2/w.2

abbrev scalars (L : Finset ℂ) := IntermediateField.adjoin ℚ (L:Set ℂ)

def rank (T : Finset Point) (p z : Point) :=
  Module.finrank (scalars (ratios T p))
    (Submodule.span (scalars (ratios T p)) (samples T p z : Set ℂ))

def rate (d f r : ℕ) (κ : ℝ) := (r:ℝ)*f.totient*d^(d-1)*κ

theorem selection (T : Finset Point) (p z : Point) :
    ∃ v : Fin (rank T p z) → ℂ, (∀ i,v i∈samples T p z) ∧
      Submodule.span (scalars (ratios T p)) (Set.range v) =
        Submodule.span (scalars (ratios T p)) (samples T p z : Set ℂ) ∧
      LinearIndependent (scalars (ratios T p)) v := by
  have := FiniteDimensional.span_of_finite (scalars (ratios T p)) (samples T p z).finite_toSet
  exact Submodule.exists_fun_fin_finrank_span_eq _ _

theorem positive (h : Base T p z) (hn : ¬Flat T) : 0<rank T p z := by
  have := FiniteDimensional.span_of_finite (scalars (ratios T p)) (samples T p z).finite_toSet
  obtain ⟨w,hw,he⟩ := h.witness hn
  have hd : twist p z w ≠ 0 := by
    rw [twist,bracket_formula _ _ _ (h.ext _ h.second) (h.ext _ hw)]
    exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr (h.ext _ h.first)) he)
      (mul_ne_zero (h.ext _ h.second) (h.ext _ hw))
  apply Nat.pos_of_ne_zero
  rw [rank,Ne,Submodule.finrank_eq_zero,Submodule.span_eq_bot]
  exact fun hh => hd (hh _ (mem_image_of_mem _ hw))


end Toric

end ComplexGap

end Directions.Critical
