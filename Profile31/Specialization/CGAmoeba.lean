/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Specialization.CGAmoebaLine
public import Profile31.Specialization.CGAmoebaSlice
public import Profile31.Torus.ExpandPower
public import Profile31.Specialization.LCExistence

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! A nontrivial algebraic monomial or an expanding torus specialization. -/

namespace ComplexGap

open Amoeba

variable {d : ℕ} {q : Fin d → ℂ} {u : ℂ}

theorem Principal.branch {P : MvPolynomial (Option (Fin d)) ℚ}
    (h : Principal q u P) (hq : ∀ i,q i≠0) (hu : u≠0) :
    (∃ a : ℤ, a≠0 ∧ ∃ b : Fin d → ℤ, IsAlgebraic ℚ (u^a * ∏ i,(q i)^(b i))) ∨
    (∃ a : ℤ, a≠0 ∧ ∃ b : Fin d → ℤ, ∃ η : ℂ, ‖η‖=1 ∧ PowerBranch q u a b η) := by
  obtain ⟨L⟩ := leaf h hu
  by_cases hr : L.Rigid
  · exact Or.inl (line_algebraic h hq hu hr)
  obtain ⟨S⟩ := slice hr hq hu
  exact Or.inr ⟨S.a none,S.nz,fun i => S.a (some i),S.η,S.one,S.branch h⟩

theorem algebraic_or_expansion (hq : AlgebraicIndependent ℚ q)
    (hu : IsAlgebraic (IntermediateField.adjoin ℚ (Set.range q)) u)
    (he : ∀ i,q i≠0) (hn : u≠0) :
    (∃ a : ℤ, a≠0 ∧ ∃ b : Fin d → ℤ, IsAlgebraic ℚ (u^a * ∏ i,(q i)^(b i))) ∨
    ∃ a : ℤ, a≠0 ∧ ∃ b : Fin d → ℤ, ∃ N : ℕ, 0<N ∧
      Expansion (fun i => ((q i)^a/u^(b i))^N) ((u^a.sign)^N) := by
  obtain ⟨P,hP⟩ := principal_exists hq hu
  rcases hP.branch he hn with h | ⟨a,ha,b,η,hη,hb⟩
  · exact Or.inl h
  exact Or.inr ⟨a,ha,b,hb.expand ha hη hn he⟩

end ComplexGap

end Directions.Critical
