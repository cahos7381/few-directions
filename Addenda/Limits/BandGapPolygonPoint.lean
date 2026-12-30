module

public import Addenda.Limits.BandGapPolygonPartition

/-!
# A totient law for all points of the plane realizing a prescribed enlargement order
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open Turn Turn.Span Phase

variable {P A B S T U : Finset ℂ} {m n h k l d N : ℕ} {x y z : ℂ} {F G : PlaneMap}


/-- All points in the plane, including the old vertices when the order stays fixed. -/
def pointOrderSet (P : Finset ℂ) (n : ℕ) : Set ℂ :=
  {x : ℂ | ExactOrder (insert x P) n}

theorem polygon_sum_point (hp : 5 ≤ P.card) (ho : ExactOrder P h) (hk : 0 < k) :
    (∑ d ∈ k.divisors, (pointOrderSet P (h*d)).ncard) = h*k := by
  obtain ⟨A,⟨ha,hs⟩,_⟩ := (polygon_order_unique hp ho (Nat.mul_pos ho.1 hk)).mpr
    (dvd_mul_right _ _)
  have he := polygon_partition hp ho hk (fun x => insert x P)
    (fun x => subset_insert x P) (fun _ => True) A (by
      intro x
      rw [true_and,whole_extension_test hp ha hs (subset_insert x P),insert_subset_iff]
      exact ⟨fun h => ⟨h,hs⟩,And.left⟩)
  simpa only [true_and,whole_card ha,pointOrderSet] using he

theorem polygon_sum_unique {f g : ℕ → ℕ}
    (he : ∀ k : ℕ, 0 < k → (∑ d ∈ k.divisors, f d) = ∑ d ∈ k.divisors, g d)
    (k : ℕ) (hk : 0 < k) : f k = g k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hi := Nat.mem_divisors_self k hk.ne'
    have hh : (∑ d ∈ k.divisors.erase k, f d) = ∑ d ∈ k.divisors.erase k, g d := by
      refine sum_congr rfl fun d hd => ?_
      obtain ⟨hne,hd'⟩ := mem_erase.mp hd
      exact ih d (lt_of_le_of_ne (Nat.divisor_le hd') hne) (Nat.pos_of_mem_divisors hd')
    have hu := he k hk
    rw [← add_sum_erase _ f hi,← add_sum_erase _ g hi,hh] at hu
    exact Nat.add_right_cancel hu

theorem polygon_point_count (hp : 5 ≤ P.card) (ho : ExactOrder P h) (hk : 0 < k) :
    (pointOrderSet P (h*k)).ncard = h * k.totient := by
  apply polygon_sum_unique (f := fun d => (pointOrderSet P (h*d)).ncard)
    (g := fun d => h * d.totient) _ k hk
  intro d hd
  rw [polygon_sum_point hp ho hd,← mul_sum,Nat.sum_totient]

end BandGap

end Directions
