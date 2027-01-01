/-
Few Directions Project. Apache-2.0.
-/
module

public import Lehmer31.Fixed.CGEasyTorsion

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Polynomial-size near-invariant sets for the exceptional templates. -/

namespace ComplexGap

theorem easy_template_marked (S : Finset (ℂ × ℂ))
    (h : (∀ z∈S, ∃ m : ℕ, 0<m ∧ z.1^m=1) ∨
      (∀ z∈S, ∀ w∈S, z.1*w.2+z.2 = w.1*z.2+w.2)) :
    ∃ H : ℕ, 1≤H ∧ ∀ n : ℕ, 2≤n →
      ∃ A : Finset ℂ, 0∈A ∧ 1∈A ∧ n≤A.card ∧ A.card≤(n+1)^H ∧
        (S.biUnion fun z => A.image (fun x => z.1*x+z.2)).card ≤ A.card + H*A.card/n := by
  rcases h with h|h
  · exact Easy.torsion h
  exact Easy.commuting h

theorem easy_template (S : Finset (ℂ × ℂ))
    (h : (∀ z∈S, ∃ m : ℕ, 0<m ∧ z.1^m=1) ∨
      ((∀ z∈S, z.1 ≠ 0) ∧ ∀ z∈S, ∀ w∈S, z.1*w.2+z.2 = w.1*z.2+w.2)) :
    ∃ H : ℕ, 1≤H ∧ ∀ n : ℕ, 2≤n →
      ∃ A : Finset ℂ, n≤A.card ∧ A.card≤(n+1)^H ∧
        (S.biUnion fun z => A.image (fun x => z.1*x+z.2)).card ≤ A.card + H*A.card/n := by
  obtain ⟨H,hH,hA⟩ := easy_template_marked S (h.imp_right And.right)
  refine ⟨H,hH,fun n hn => ?_⟩
  obtain ⟨A,_,_,ha⟩ := hA n hn
  exact ⟨A,ha⟩

end ComplexGap

end Directions.Critical
