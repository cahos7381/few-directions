module

public import Addenda.Configurations.EraseData

/-!
# Rotating a marked polygon preserves the degree and the normalized order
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
namespace Deletion

variable {h i j k l n m d e f : ℕ} {z x y p u v w a b c t : ℂ}
variable {O A B X Y U : Finset ℂ} {S T : Finset (Finset ℂ)}

theorem through_mem : X ∈ through S t ↔ X ∈ S ∧ t ∈ X := mem_filter

theorem degree_le (hz : z ≠ 0) (A : Finset ℂ) (p t : ℂ) :
    degree A p t ≤ degree (rotate z A) (z^2*p) (z*t) := by
  apply card_le_card_of_injOn (rotate z)
  · intro X hx
    obtain ⟨hx,ht⟩ := through_mem.mp hx
    exact through_mem.mpr ⟨rot_test hz hx,mem_image_of_mem _ ht⟩
  exact (Function.LeftInverse.injective (rot_inv hz)).injOn

theorem degree_eq (hz : z ≠ 0) (A : Finset ℂ) (p t : ℂ) :
    degree (rotate z A) (z^2*p) (z*t) = degree A p t := by
  have he := degree_le (inv_ne_zero hz) (rotate z A) (z^2*p) (z*t)
  rw [rot_inv hz,inv_pow,inv_mul_cancel_left₀ (pow_ne_zero _ hz),inv_mul_cancel_left₀ hz] at he
  exact Nat.le_antisymm he (degree_le hz A p t)

theorem scale_rot (hz : z ≠ 0) (p t : ℂ) : scale (z^2*p) (z*t) = scale p t := by
  rw [scale,scale,mul_pow,mul_div_mul_left _ _ (pow_ne_zero _ hz)]

theorem degree_zero (ht : t ∉ A) : degree A p t = 0 := by
  apply card_eq_zero.mpr
  apply filter_eq_empty_iff.mpr
  intro X hx hm
  exact ht ((mem_tests.mp hx).1 hm)

theorem small (hs : d ∈ ({6,12,30,42,60} : Finset ℕ)) (ht : t ∈ roots d) :
    degree (roots d) (Apex.edge d) t = price d (scale (Apex.edge d) t) := by
  simp only [mem_insert,mem_singleton] at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl
  · exact value6 ht
  · exact value12 ht
  · exact value30 ht
  · exact value42 ht
  exact value60 ht

end Deletion
end Triple

end Trace

end Directions
