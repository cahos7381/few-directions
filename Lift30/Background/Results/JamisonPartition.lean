module

public import Lift30.Background.Rigidity.QuadSumCubic

/-!
# Affine enumeration of extremal triples by bounded integer partitions
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open scoped Classical Pointwise
open Wiring Turn Turn.Shapes Turn.Petals Phase
variable {P S : Finset ℂ} {n m i j k h r N : ℕ} {g : ℂ} {F : PlaneMap}

open Turn.Parts
variable {t : ℕ}

theorem jamison_three_free_form (ht : 3≤t) (hp : 0<N) (hg : IsPrimitiveRoot g N) :
    S⊆roots N ∧ arc g t⊆S ∧ S.card=t+3 ∧ (lines S).card=5*t ↔
      ∃ a b c, Best N t a b c ∧ S=insert (g^c) (insert (g^b) (insert (g^a) (arc g t))) := by
  rw [←peak_mem,peak_iff ht hp hg]
  simp only [as_insert]

theorem jamison_three_free_rigid (ht : 3≤t) (hp : 0<N) (hg : IsPrimitiveRoot g N)
    (hs : S∈peak g N t) (he : S.image F=S) : F=AffineEquiv.refl ℝ ℂ :=
  no_symmetry ht hp hg hs he

theorem jamison_three_free_count (ht : 3≤t) (hp : 0<N) (hg : IsPrimitiveRoot g N) :
    ((peak g N t).image affineClass).card=Parts.formula N t ∧
    (peak g N t).card=2*Parts.formula N t ∧
    (free g N t).card=2*N*Parts.formula N t := by
  rw [←closed ht]
  exact ⟨peak_shapes ht hp hg,peak_size ht hp hg,free_size ht hp hg⟩

theorem jamison_three_free_min_classes (ht : 3≤t) (hg : IsPrimitiveRoot g (7*t-2)) :
    ((peak g (7*t-2) t).image affineClass).card=if t=3 then 2 else 1 :=
  (peak_shapes ht (by omega) hg).trans (sharp ht)

end Directions
