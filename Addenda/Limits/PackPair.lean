module

public import Addenda.Limits.PackGeometric

/-!
# Recognizing the excluded pairs by their indices
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners
open scoped Classical
open Trim LinearBound

namespace Triple
namespace Packing

variable {h i j k l n m a b c d t : ℕ} {z x y p : ℂ}
variable {L R W : List ℕ} {A X : Finset ℂ}

def checkPair (h i j : ℕ) : Bool := (i+h/2 != j) && ((i+j)%h != h/2+1)

namespace Spec
variable (q : Spec h t) (hz : IsPrimitiveRoot z h)
include q hz

theorem half : z^(h/2) = -1 := by
  have he := Nat.mul_div_cancel' (even_iff_two_dvd.mp q.even)
  exact Phase.half_neg (by rwa [he]) (by have := q.large;omega)

theorem avoid (hx : x ∈ roots h) : x^2 ≠ z := by
  intro he
  have hi := q.half hz
  rw [←he,←pow_mul,Nat.mul_div_cancel' (even_iff_two_dvd.mp q.even),(mem_roots q.pos).mp hx] at hi
  norm_num at hi

theorem antipode (h₁ : i < j) (h₂ : j < h) : z^i + z^j = 0 ↔ i+h/2 = j := by
  have hn := pow_ne_zero i (hz.ne_zero q.pos.ne')
  have hr : 2*(h/2) = h := Nat.mul_div_cancel' (even_iff_two_dvd.mp q.even)
  constructor
  · intro he
    have ht : z^(j-i) = z^(h/2) := by
      apply mul_left_cancel₀ hn
      rw [←pow_add,Nat.add_sub_of_le h₁.le,q.half hz,mul_neg_one]
      exact eq_neg_of_add_eq_zero_right he
    have hx := hz.pow_inj (by omega) (by omega) ht
    omega
  intro he
  rw [←he,pow_add,q.half hz,mul_neg_one,add_neg_cancel]

theorem parallel_iff (i j : ℕ) : z^i * z^j = -z ↔ (i+j)%h = h/2+1 := by
  have hi : z^(h/2+1) = -z := by rw [pow_succ,q.half hz,neg_one_mul]
  rw [←pow_add,←pow_mod_orderOf z (i+j),←hz.eq_orderOf,←hi]
  exact ⟨hz.pow_inj (Nat.mod_lt _ q.pos) (by have := q.large;omega),congrArg (z^·)⟩

theorem pair (h₁ : i < j) (h₂ : j < h) :
    checkPair h i j = true ↔ apart (z^i) (z^j) z := by
  simp only [checkPair,Bool.and_eq_true,bne_iff_ne,apart,ne_eq,q.antipode hz h₁ h₂,q.parallel_iff hz]

end Spec

end Packing
end Triple

end Trace

end Directions
