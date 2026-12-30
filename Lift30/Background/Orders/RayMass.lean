module

public import Lift30.Background.Orders.RayOdd

/-!
# Three forms of the incidence bound
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Ray

open scoped Classical
open Wiring Corners Jet
variable {P A B U O : Finset ℂ} {a b c d p q x y : ℂ} {F : PlaneMap}
  {h m n v o r s k j L M W : ℕ}

open LinearBound

theorem exceptional (p : ℂ) (O : Finset ℂ) :
    (O.filter (fun q => p^2 = q^2)).card ≤ 2 := by
  have hs : O.filter (fun q => p^2 = q^2) ⊆ {p,-p} := by
    intro q hq
    rw [mem_insert,mem_singleton]
    exact sq_eq_sq_iff_eq_or_eq_neg.mp (mem_filter.mp hq).2.symm
  exact (card_le_card hs).trans ((card_insert_le ..).trans (by simp))

theorem energy (hs : A ⊆ P) (hh : 0 < h) (ha : A ⊆ roots h)
    (hl : ∀ p ∈ poles P, A.card-L ≤ (outside h A p).card)
    (hm : ∀ p ∈ poles P, ∀ q ∈ poles P, p^2 ≠ q^2 →
        (outside h A p ∩ outside h A q).card ≤ M) :
    (poles P).card * (A.card-L)^2 ≤ (free P h).card * (M*(poles P).card + 2*A.card) :=
  expense (outside h A) (fun p q => p^2=q^2) (fun _ => visible hs ha hh) hl
    (fun p _ => upper h p) (fun p _ => exceptional p _) hm

theorem mass (hs : A ⊆ P) (hh : 0 < h) (ha : A ⊆ roots h) :
    (poles P).card * (A.card-18)^2 ≤ (free P h).card * (54*(poles P).card + 2*A.card) :=
  energy hs hh ha (fun _ => dark hh ha) (fun _ hp _ hq he => (meet ha hh hp hq he).1)

theorem odd_mass (hg : General P) (hs : A ⊆ P) (hh : 0 < h) (ha : A ⊆ roots h)
    (ho : Odd h) :
    (poles P).card * (A.card-4)^2 ≤ (free P h).card * (12*(poles P).card + 1*A.card) := by
  refine expense (outside h A) (fun p q => p=q) (fun _ => visible hs ha hh)
    (fun _ => odd_dark hg hs hh ha ho) (fun p _ => upper h p) ?_
    (fun _ hp _ hq => odd_meet ha hh ho hp hq)
  intro p _
  exact (card_le_card (show (poles P).filter (fun q => p=q) ⊆ {p} from
    fun q hq => mem_singleton.mpr (mem_filter.mp hq).2.symm)).trans_eq (card_singleton _)

end Ray

end Directions
