module

public import Addenda.Incidence.Trine4Double

/-!
# A closed count for the axis of every free triple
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

def value (h : ℕ) (Y : Finset ℂ) :=
  (if Trine.square h Y then 6 else 0) + if 3 ∣ h then 2*(squares h Y).card else 0

theorem exact_count (Q : TripleSet h Y) (hh : 40<h) :
    extra (roots h) (key Y) = Four.value h Y := by
  rw [(Q.model_one hh).2.2.2.2.2.1]
  have hd : Disjoint (typeTwo h Y) (typeOne h Y) :=
    disjoint_left.mpr fun _ ha hb => disjoint Q (mem_filter.mp ha).2 (mem_filter.mp hb).2
  have hu : typeTwo h Y ∪ typeOne h Y = tests (roots h) (key Y) := by
    ext X
    rw [typeTwo,typeOne,mem_union,mem_filter,mem_filter,←and_or_left]
    exact and_iff_left_of_imp (classify Q hh)
  rw [←hu,card_union_of_disjoint hd,quadratic_count Q hh,linear_count Q hh]
  rfl

theorem below (hh : 40 < h) : Spectrum.floorCount h + 12 < Triple.value h := by
  have ht := Triple.value_add h
  have hx := Numeric.choose (2*(h/4))
  have hs : 20*(2*(h/4)) ≤ (2*(h/4))^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul_right _ (by omega)
  unfold Spectrum.floorCount
  omega

theorem bound (Q : TripleSet h Y) (hh : 40<h) :
    extra (roots h) (key Y) ≤ 12 := by
  rw [exact_count Q hh,Four.value]
  have ht : (squares h Y).card≤3 := (card_filter_le ..).trans_eq Q.clean.size
  split_ifs <;> omega

end Four

end Trine

end Trace

end Directions
