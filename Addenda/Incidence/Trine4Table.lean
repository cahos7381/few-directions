module

public import Addenda.Incidence.Trine4Parity

/-!
# Offsets greater than two supplied by free triples
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners Trim LinearBound
open scoped Classical

namespace Trine
namespace Four

open Atoms Frequency Tangencies Generic Triple
variable {P A B X Y : Finset ℂ} {h n m k j d K : ℕ} {S T : Finset Mark}
variable {p q u v r x y z t w : ℂ} {a c : Mark} {W : ℂ → ℕ}
variable {e f : ℂ → ℤ} {L : Mark → ℂ → ℤ} {τ : ℂ → ℂ} {d' : ℤ}
variable {D : ℂ → ℤ} {s : ℂ → ℂ}
variable {i j' k' : Mark} {a' b c' l : ℂ} {J : ℤ} {E : ℂ → ℂ → ℤ} {Z : Finset ℂ} {C : ℂ → ℂ} {ρ : ℂ} {α β γ δ : ℂ}

def offsets (k : ℕ) : Finset ℕ := if 3 ∣ k then
  (if Even k then {4,8,12} else {6,10}) else {6}

theorem table (k j : ℕ) :
    j ∈ offsets k ↔ 2 < j ∧ ∃ m ≤ 3, offset k m=j := by
  have he : (∃ m ≤ 3, offset k m=j) ↔
      offset k 0=j ∨ offset k 1=j ∨ offset k 2=j ∨ offset k 3=j := by
    constructor
    · rintro ⟨m,hm,he⟩
      interval_cases m <;> simp [he]
    rintro (h|h|h|h)
    · exact ⟨0,by decide,h⟩
    · exact ⟨1,by decide,h⟩
    · exact ⟨2,by decide,h⟩
    exact ⟨3,by decide,h⟩
  rw [he,offsets]
  by_cases hd : 3 ∣ k <;> by_cases hv : Even k <;>
    simp only [hd,hv,ite_true,ite_false,mem_insert,mem_singleton,offset] <;>
    simp only [Nat.even_iff] at * <;> split_ifs <;> omega

end Four

end Trine

end Trace

end Directions
