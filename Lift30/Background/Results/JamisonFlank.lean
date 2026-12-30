module

public import Lift30.Background.Rigidity.FlankFree

/-!
# Exact order thresholds, representatives and counts with two vertices outside a run
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open scoped Classical Pointwise
open Wiring Turn Turn.Shapes Turn.Petals Phase
variable {P S : Finset ℂ} {n m i j k h r N : ℕ} {g : ℂ} {F : PlaneMap}

open Turn.Flank
variable {t : ℕ}

theorem jamison_first_band (hn : 5≤n) (ht : 2≤t) (hs : t≤n) (hp : 0<N)
    (hg : IsPrimitiveRoot g N) (hl : 2*n≤m+3) (hu : m+11≤4*n) :
    Run.Has g N n m t ↔ m≤N ∧ m+(t-2).choose 2≤n.choose 2 :=
  first_band hn ht hs hp hg hl hu

theorem jamison_first_orders (hn : 5≤n) (hp : 0<N) (hl : 2*n≤m+3) (hu : m+11≤4*n) :
    (∃ S : Finset ℂ, S.card=n ∧ (lines S).card=m ∧ ExactOrder S N) ↔ m≤N :=
  first_orders hn hp hl hu

theorem jamison_two_free (ht : 3≤t) (hp : 0<N) (hg : IsPrimitiveRoot g N) (hl : 2*t+1≤m) :
    Run.Has g N (t+2) m t ↔ m≤N ∧ (m≤4*t-3 ∨ m=4*t-2 ∧ 5*t-4≤N) :=
  two_iff ht hp hg hl

theorem jamison_two_free_threshold (ht : 3≤t) (hp : 0<N) (hg : IsPrimitiveRoot g N) :
    Run.Has g N (t+2) (4*t-2) t ↔ 5*t-4≤N :=
  max_iff ht hp hg

theorem jamison_two_free_form (ht : 3≤t) (hp : 0<N) (hg : IsPrimitiveRoot g N) :
    S⊆roots N ∧ arc g t⊆S ∧ S.card=t+2 ∧ (lines S).card=4*t-2 ↔
      ∃ b c, (2*t-2≤b ∧ b+t≤c ∧ c+t-1≤N ∧ (b+c≤N ∨ N+2*t-2≤b+c)) ∧
        S=insert (g^c) (insert (g^b) (arc g t)) := by
  rw [←peak_iff,Flank.model ht hp hg]
  simp only [Layout,as_insert]

theorem jamison_two_free_rigid (ht : 3≤t) (hp : 0<N) (hg : IsPrimitiveRoot g N)
    (hs : S∈peak g N t) (he : S.image F=S) : F=AffineEquiv.refl ℝ ℂ :=
  no_symmetry ht hp hg hs he

theorem jamison_two_free_count (ht : 3≤t) (hp : 0<N) (hg : IsPrimitiveRoot g N) :
    ((peak g N t).image affineClass).card=Flank.classCount N t ∧
    (peak g N t).card=2*Flank.classCount N t ∧
    (free g N t).card=2*N*Flank.classCount N t :=
  ⟨peak_shapes ht hp hg,peak_size ht hp hg,free_size ht hp hg⟩

end Directions
