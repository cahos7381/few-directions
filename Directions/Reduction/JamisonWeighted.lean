module

public import Directions.Reduction.ChargeReal
public import Directions.Reduction.ChargeBlocks

/-!
# Sharp weighted direction bound and obstruction to nontrivial clusters
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open scoped Classical
open Occupancy
variable {P V : Finset ℂ} {w M : ℂ → ℕ} {F : ℂ → Finset ℂ}

theorem jamison_weight_two (hn : ¬Collinear ℝ (V : Set ℂ)) (hm : capacity V w M) :
    2*(∑ x∈V, w x) ≤ ∑ d∈codes V, M d :=
  Charge.weighted Median.opposed hn hm

theorem jamison_weight_real {u W : ℂ → ℝ} (hn : ¬Collinear ℝ (V : Set ℂ))
    (hu : ∀ x∈V, 0 ≤ u x) (hm : Charge.bounds V u W) :
    2*(∑ x∈V, u x) ≤ ∑ d∈codes V, W d :=
  Charge.real_weight hm hu hn

theorem jamison_clusters_two (hg : General P) (hn : ¬Collinear ℝ (V : Set ℂ))
    (hr : represents P V w F) (hd : (↑(codes V) : Set ℂ).PairwiseDisjoint F)
    (hs : ∀ d∈codes V, F d ⊆ codes P) :
    2*(∑ x∈V, w x) ≤ (lines P).card + (lines V).card :=
  Charge.clusters Median.opposed hg hn hr hd hs

theorem jamison_clusters_singletons (hg : General P) (hn : ¬Collinear ℝ (V : Set ℂ))
    (hr : represents P V w F) (hd : (↑(codes V) : Set ℂ).PairwiseDisjoint F)
    (hs : ∀ d∈codes V, F d ⊆ codes P)
    (hp : ∀ x∈V, 1 ≤ w x) (he : P.card ≤ ∑ x∈V, w x)
    (hm : 2*(lines P).card + 2 < 3*P.card) :
    ∀ x∈V, w x = 1 :=
  Charge.singleton_sites Median.opposed hg hn hr hd hs hp he hm

end Directions
