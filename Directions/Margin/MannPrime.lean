module

public import Directions.Occupancy.RootTransfer
public import Mathlib.NumberTheory.Primorial

/-!
# Prime descent for a short relation among roots of unity
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Mann

open scoped Classical Pointwise
variable {ι α β : Type*} {S T : Finset ι} {x y z a b c u v : ℂ}
  {f g : ι → ℂ} {h n m p q k r s t j L K : ℕ}

theorem split (hn : ¬h ∣ primorial L) :
    ∃ p k : ℕ, p.Prime ∧ h=p*k ∧ (p ∣ k ∨ L < p) := by
  by_cases hs : Squarefree h
  · by_contra! hc
    apply hn
    rw [← Nat.prod_primeFactors_of_squarefree hs,Nat.prod_primeFactors_dvd_iff
      (primorial_ne_zero L)]
    intro p hp
    obtain ⟨h₁,h₂,_⟩ := Nat.mem_primeFactors.mp hp
    apply Nat.mem_primeFactors.mpr
    refine ⟨h₁,h₁.dvd_primorial_iff.mpr ?_,primorial_ne_zero _⟩
    obtain ⟨k,hk⟩ := h₂
    exact (hc p k h₁ hk).2
  rw [Nat.squarefree_iff_prime_squarefree] at hs
  push Not at hs
  obtain ⟨p,hp,k,hk⟩ := hs
  exact ⟨p,p*k,hp,hk.trans (mul_assoc p p k),Or.inl (dvd_mul_right ..)⟩

end Mann

end Directions
