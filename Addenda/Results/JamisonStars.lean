module

public import Addenda.Limits.LoomCost

/-!
# Density and nested multipartite extraction in stars of direction blocks
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open scoped Classical
open Wiring Wiring.Sectors
variable {D q r : ℕ}

theorem jamison_star_density (hd : 2 ≤ D) (hr : 0 < r) :
    ∃ L N : ℕ, 0 < L ∧ ∀ P : Finset ℂ, Regular P → N ≤ P.card →
      (lines P).card ≤ D*P.card → ¬Chief P D →
      ∀ M : ℕ, 0 < M → L*M ≤ P.card → ∀ A, Substars P (L*M) A →
      P.card^2 ≤ r*selections P (periods P.card D (L*M)) A →
      L*M*P.card^2 ≤ 4*(D+1)*r^2*L*seams P (L*M) (periods P.card D (L*M)) A :=
  Sectors.star_density hd hr

theorem jamison_multipartite_substars (hd : 2 ≤ D) (hr : 0 < r) (k : ℕ) :
    ∃ L N s : ℕ, 0 < L ∧ 0 < s ∧ ∀ P : Finset ℂ, Regular P → N ≤ P.card →
      (lines P).card ≤ D*P.card → ¬Chief P D →
      ∀ M : ℕ, 0 < M → L*M ≤ P.card → ∀ A, Substars P (L*M) A →
      P.card^2 ≤ r*selections P (periods P.card D (L*M)) A →
      ∃ b, ∃ x ∈ P, Parts P (L*M) b (A b x) s (k+1) :=
  Sectors.multipartite_substars hd hr k

theorem jamison_braced_pairs (hd : 2 ≤ D) (hq : 0 < q) (k : ℕ) :
    ∃ L G N s : ℕ, 0 < L ∧ 0 < G ∧ 0 < s ∧ ∀ P : Finset ℂ, Regular P → N ≤ P.card →
      (lines P).card ≤ D*P.card → ¬Chief P D →
      ∀ M : ℕ, 0 < M → L*G*M ≤ P.card →
        q*(unbraced P L (L*G*M) s k).card < P.card^2 :=
  Sectors.braced_pairs hd hq k

theorem jamison_nested_stars (hd : 2 ≤ D) (hr : 0 < r) (j k : ℕ) :
    ∃ L G H N s t : ℕ, 0 < L ∧ 0 < G ∧ 0 < H ∧ 0 < s ∧ 0 < t ∧
      ∀ P : Finset ℂ, Regular P → N ≤ P.card → (lines P).card ≤ D*P.card → ¬Chief P D →
      ∀ M T : ℕ, 0 < M → 0 < T →
      let B := L*(G*M)
      let K := B*(H*T)
      K ≤ P.card →
        Frequent P D K r (Adding P K s k (Adding P B t j (Triangular P L))) :=
  Sectors.nested_stars hd hr j k

end Directions
