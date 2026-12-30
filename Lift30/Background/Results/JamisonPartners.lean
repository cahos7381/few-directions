module

public import Directions.Reduction.LoomForecast

/-!
# Blockwise coverings, monochromatic extension on both sides, and failed predictions
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open scoped Classical
open Wiring Wiring.Sectors
variable {D q : ℕ}

theorem jamison_one_sided_sparse (hd : 2 ≤ D) (hq : 0 < q) (w : ℕ) :
    ∃ L N : ℕ, 0 < L ∧ ∀ P : Finset ℂ, Regular P → N ≤ P.card →
      (lines P).card ≤ D*P.card → ¬Chief P D →
      ∀ E ⊆ Sectors.pairs P, OneEnclosed P E L w → q*E.card < P.card^2 :=
  Sectors.one_sparse hd hq w

theorem jamison_colored_mates (α : Type*) [Fintype α] (hd : 2 ≤ D) (hq : 0 < q) (k : ℕ) :
    ∃ L N : ℕ, 0 < L ∧ ∀ P : Finset ℂ, Regular P → N ≤ P.card →
      (lines P).card ≤ D*P.card → ¬Chief P D →
      ∀ c : ℕ → ℂ → α, q*(lonely P L k c).card < P.card^2 :=
  Sectors.partners α hd hq k

theorem jamison_forecast (α : Type*) (hd : 2 ≤ D) (hq : 0 < q) :
    ∃ L N : ℕ, 0 < L ∧ ∀ P : Finset ℂ, Regular P → N ≤ P.card →
      (lines P).card ≤ D*P.card → ¬Chief P D →
      ∀ c g : ℕ → ℂ → α,
        q*(predicted P L c g).card < P.card^2 + q*(monoEdges P L c).card*L :=
  Sectors.forecast α hd hq

theorem jamison_unpredictable (α : Type*) (hd : 2 ≤ D) (hq : 0 < q) :
    ∃ L N : ℕ, 0 < L ∧ ∀ P : Finset ℂ, Regular P → N ≤ P.card →
      (lines P).card ≤ D*P.card → ¬Chief P D →
      ∀ c : ℂ → α, (∀ a, 2*q*(P.filter fun x => c x = a).card*L ≤ P.card) →
      ∀ g : ℕ → ℂ → α, q*(predicted P L (fun _ => c) g).card < P.card^2 :=
  Sectors.color_unpredictable α hd hq

end Directions
