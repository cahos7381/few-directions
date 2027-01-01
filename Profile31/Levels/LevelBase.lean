/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Local.LCFreeLimit
public import Profile31.Algebraic.CGAlgebraic

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Levels

/-! A pair of points at different heights sets a multiplier.
Commutators with that multiplier measure the transverse rank. -/

open IntermediateField Real LocalSize Fibres
variable {A : Finset ℂ} {T : Finset Point} {p z w : Point} {q : ℂ}

def twist (p z w : Point) := bracket (chart p z) (chart p w)

def samples (T : Finset Point) (p z : Point) := T.image (twist p z)

def dim (T : Finset Point) (p z : Point) :=
  Module.finrank ℚ⟮p.2/z.2⟯ (Submodule.span ℚ⟮p.2/z.2⟯ (samples T p z : Set ℂ))

structure Base (T : Finset Point) (p z : Point) : Prop where
  ext : ∀ w∈T, w.2≠0
  first : p∈T
  second : z∈T
  distinct : p.2≠z.2

structure Two (T : Finset Point) (p z : Point) : Prop extends Base T p z where
  levels : ∀ w∈T, w.2=p.2 ∨ w.2=z.2

theorem Base.nonzero (h : Base T p z) : p.2/z.2≠0 :=
  div_ne_zero (h.ext _ h.first) (h.ext _ h.second)

theorem Base.diff (h : Base T p z) : p.2/z.2≠1 :=
  fun hh => h.distinct ((div_eq_one_iff_eq (h.ext _ h.second)).mp hh)

theorem basis (T : Finset Point) (p z : Point) :
    ∃ v : Fin (dim T p z) → ℂ, (∀ i, v i ∈ samples T p z) ∧
      Submodule.span ℚ⟮p.2/z.2⟯ (Set.range v) =
        Submodule.span ℚ⟮p.2/z.2⟯ (samples T p z : Set ℂ) ∧
      LinearIndependent ℚ⟮p.2/z.2⟯ v := by
  have := FiniteDimensional.span_of_finite ℚ⟮p.2/z.2⟯ (samples T p z).finite_toSet
  exact Submodule.exists_fun_fin_finrank_span_eq _ _

theorem Base.dim_pos (h : Base T p z) (hn : ∃ w∈T, determinant p z w ≠ 0) :
    1 ≤ dim T p z := by
  obtain ⟨w,hw,hn⟩ := hn
  have ht : twist p z w ≠ 0 := by
    rw [twist,bracket_formula _ _ _ (h.ext _ h.second) (h.ext _ hw)]
    exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr (h.ext _ h.first)) hn)
      (mul_ne_zero (h.ext _ h.second) (h.ext _ hw))
  have := FiniteDimensional.span_of_finite ℚ⟮p.2/z.2⟯ (samples T p z).finite_toSet
  apply Nat.pos_of_ne_zero
  unfold dim
  rw [Ne,Submodule.finrank_eq_zero,Submodule.span_eq_bot]
  exact fun hu => ht (hu _ (mem_image_of_mem _ hw))

end Levels

end ComplexGap

end Directions.Critical
