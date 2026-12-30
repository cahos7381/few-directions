module

public import Lift30.Background.Orders.SightAngle

/-!
# All rational angles in one finite family have a common denominator
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Sight

open scoped Classical Pointwise
open Jet
variable {P A B S T U V W : Finset ℂ} {x y z a b c d e p q u v w : ℂ}
  {h m n k j l r s t L K : ℕ} {F : PlaneMap}

theorem denominator (P : Finset ℂ) :
    ∃ h : ℕ, 0<h ∧ ∀ z∈P, P.filter (fun x => rational (x-z)) = neighbors P h z := by
  have hi (i) (hi : i∈rationalCodes P) : ∃ n : ℕ, 0<n ∧ (id i)^n=1 := (mem_filter.mp hi).2
  obtain ⟨h,hh,he⟩ := Torsion.common_order hi hi
  refine ⟨h,hh,fun z hz => ?_⟩
  ext x
  rw [member,mem_filter]
  refine and_congr_right fun hx => ⟨fun hr => ?_,fun hr => ?_⟩
  · have hn : x≠z := sub_ne_zero.mp hr.1
    exact (he _ (mem_filter.mpr ⟨code_sub_mem hx hz hn,rational_iff.mp hr⟩)).1
  exact rational_iff.mpr ⟨h,hh,(mem_roots hh).mp hr⟩

theorem pair_order (P : Finset ℂ) : ∃ h : ℕ, 0<h ∧ countPairs P = edges P h := by
  obtain ⟨h,hh,he⟩ := denominator P
  exact ⟨h,hh,sum_congr rfl fun z hz => congrArg card (he z hz)⟩

theorem few_pairs (hg : General P) (hn : 2000 ≤ P.card)
    (hm : 2*(lines P).card + 3 < 3*P.card)
    (hf : ¬regular P (lines P).card) : (countPairs P)^3 ≤ P.card^5*constant := by
  obtain ⟨h,hh,he⟩ := pair_order P
  rw [he]
  exact rational_bound hg hn hm hf hh

theorem forces_regular (hg : General P) (hn : 2000 ≤ P.card)
    (hm : 2*(lines P).card + 3 < 3*P.card)
    (he : P.card^5*constant < (countPairs P)^3) : regular P (lines P).card :=
  by_contra (fun hf => he.not_ge (few_pairs hg hn hm hf))

theorem positive_density (hn : 0<n) (hk : k^3*constant < n) (he : n^2 ≤ k*s) :
    n^5*constant < s^3 := by
  have ht := Nat.pow_le_pow_left he 3
  have h₁ := Nat.mul_lt_mul_of_pos_left hk (pow_pos hn 5)
  have h₂ : k^3 * (n^5 * constant) < k^3*s^3 := by linarith only [ht,h₁]
  exact lt_of_not_ge (fun h => h₂.not_ge (Nat.mul_le_mul_left _ h))

end Sight

end Directions
