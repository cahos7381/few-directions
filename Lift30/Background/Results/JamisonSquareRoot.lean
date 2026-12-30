module

public import Lift30.Background.Orders.RayCandidate

/-!
# A square-root criterion in the sharp direction problem
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open scoped Classical Pointwise
open Wiring Turn Jet
variable {P S : Finset ℂ} {n m i j k h r N : ℕ} {g : ℂ} {F : PlaneMap}


/-- The containing regular polygon can have any order, even much larger than m. -/
theorem jamison_square_root (hg : General P) (hn : 2000 ≤ P.card)
    (hm : 2*(lines P).card + 3 < 3*P.card)
    (hs : S ⊆ P) (hh : 0 < h) (ha : S.image F ⊆ roots h)
    (ht : 54*(lines P).card ≤ S.card^2 ∨
      (¬4 ∣ h ∧ 48*(lines P).card ≤ S.card^2) ∨
      (Odd h ∧ 12*(lines P).card ≤ (S.card-2)^2)) :
    ∃ G : PlaneMap, P.image G ⊆ roots (lines P).card :=
  Ray.force hg hn hm hs hh ha ht

theorem jamison_square_root_equiv (hg : General P) (hn : 2000 ≤ P.card)
    (hm : 2*(lines P).card + 3 < 3*P.card) :
    (∃ G : PlaneMap, P.image G ⊆ roots (lines P).card) ↔
      ∃ (S : Finset ℂ) (F : PlaneMap) (h : ℕ),
        S ⊆ P ∧ 0 < h ∧ S.image F ⊆ roots h ∧ 9*Nat.sqrt P.card+9 ≤ S.card :=
  Ray.size_witness hg hn hm

theorem jamison_square_root_extension (hg : General P) (hn : 2000 ≤ P.card)
    (hm : 2*(lines P).card + 3 < 3*P.card)
    (hs : ∀ q ∈ S, q ∈ P ∨ 2*slack P < (Jet.hits P q).card)
    (hh : 0 < h) (ha : S.image F ⊆ roots h)
    (ht : Ray.threshold S.card (lines P).card h) :
    ∃ G : PlaneMap, P.image G ⊆ roots (lines P).card :=
  Ray.candidates hg hn hm hs hh ha ht

theorem jamison_rotation (hg : General P) (hn : 2000 ≤ P.card)
    (hm : 2*(lines P).card + 3 < 3*P.card) (hh : 0 < h)
    (hr : IsPrimitiveRoot g h) (hs : ∀ y ∈ P.image F, g*y ∈ P.image F)
    (ht : Ray.threshold h (lines P).card h) :
    ∃ G : PlaneMap, P.image G ⊆ roots (lines P).card :=
  Ray.from_rotation hg hn hm hh hr hs ht

end Directions
