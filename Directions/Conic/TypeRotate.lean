module

public import Directions.Conic.TypeSteps

/-!
# Recovering the step of a rotated run
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Shapes

open scoped Classical Pointwise
open Wiring Turn Phase
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v d : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}


theorem ratio_step (hn : 3≤n) (hd : Distinct g (2*n-2)) (hg : g≠0)
    (hw : Distinct w (2*n-2)) (hz : z≠0) (hw' : w≠0)
    (hs : ∀ i<n, z*w^i∈arc g n) : w=g ∨ w=g⁻¹ := by
  have ht (i : ℕ) : ∃ r, i<n → r<n ∧ g^r=z*w^i := by
    by_cases he : i<n
    · obtain ⟨r,hr⟩ := mem_arc.mp (hs _ he)
      exact ⟨r,fun _ => hr⟩
    exact ⟨0,fun h => (he h).elim⟩
  choose a ha using ht
  have hi (i j : ℕ) (hi : i<n) (hj : j<n) (h : i≠j) : a i≠a j := by
    intro he
    have hv := (ha i hi).2
    rw [he,(ha j hj).2] at hv
    exact h (hw.inj hw' (by omega) (by omega) (mul_left_cancel₀ hz hv.symm))
  have hh (i : ℕ) (h : i+2<n) : a i+a (i+2)=2*a (i+1) := by
    apply index_midpoint hd hg (ha i (by omega)).1 (ha (i+1) (by omega)).1
      (ha _ h).1 (hi _ _ (by omega) h (by omega))
    rw [(ha i (by omega)).2,(ha (i+2) h).2,(ha (i+1) (by omega)).2,
      pow_add w i 2,pow_succ]
    ring
  have h₀ := (ha 0 (by omega)).2
  have h₁ := (ha 1 (by omega)).2
  rw [pow_zero,mul_one] at h₀
  rw [pow_one] at h₁
  rcases step_bound a hn (fun i h => (ha i h).1) (hi _ _ (by omega) (by omega) (by omega)) hh with h|h
  · rw [h,pow_succ,h₀] at h₁
    exact .inl (mul_left_cancel₀ hz h₁.symm)
  rw [h,pow_succ,h₁,mul_assoc] at h₀
  right
  apply mul_right_cancel₀ hg
  rw [inv_mul_cancel₀ hg]
  exact mul_left_cancel₀ hz (by rw [h₀,mul_one])

end Turn.Shapes

end Directions
