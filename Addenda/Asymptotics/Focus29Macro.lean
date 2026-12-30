module

public import Addenda.Asymptotics.Focus29Lists
public import Directions.Conic.SectorRectangle

/-!
# Robust local independence with no spacing or scale hypotheses

At every fixed direction ratio below two, a configuration without a
principal conic forces arbitrarily large bounded-height independence
at almost every pair. A corollary gives linearly many failures for
every finite list, at relative error measured gap by gap.
-/

@[expose] public section
noncomputable section

open Finset Directions.Grid Directions.Wiring Directions.Wiring.Sectors

namespace Directions.BandGap.Escape28.Clock.Focus

open scoped Classical

variable {c : ℝ} {q : ℕ}

theorem pair_mass {P : Finset ℂ} (hp : Wiring.Regular P) (hn : 2 ≤ P.card) :
    P.card^2 ≤ 4*(Sectors.pairs P).card := by
  have h := Sectors.pair_count hp
  rw [sq]
  have := Nat.mul_le_mul_left P.card hn
  omega

theorem universal_lists (r : ℕ) (hc : c < 2) (hq : 0 < q) :
    ∃ K N : ℕ, 2 ≤ K ∧
    ∀ P : Finset ℂ, Wiring.Regular P →
      N ≤ P.card → ((lines P).card:ℝ) ≤ c*P.card → ¬Chief P 2 →
      ∀ a b : ℕ, ∀ E ⊆ Sectors.pairs P, P.card^2 ≤ q*E.card →
        (∀ e ∈ E, a ≤ tick P e.1 e.2 ∧ tick P e.1 e.2 ≤ b) →
      ∀ g : Fin r → ℝ, P.card ≤ K*((Ico a b).filter fun i =>
        ∀ j, delta (slopeSet P) i < (K:ℝ)*|delta (slopeSet P) i-g j|).card := by
  obtain ⟨M,K,N,_,hk,h⟩ := variable_lists r hc hq
  refine ⟨K,N,hk,fun P hp hn hm h₀ a b E he hw hv g =>
    h P hp hn hm h₀ a b E he hw hv _ ?_⟩
  intro e _
  refine ⟨g,fun i hi hu _ => ?_⟩
  by_contra! hg
  exact hu (mem_filter.mpr ⟨hi,hg⟩)

end Directions.BandGap.Escape28.Clock.Focus

namespace Directions

open BandGap.Escape28.Clock BandGap.Escape28.Clock.Focus
open scoped Classical

/-- Within M ranks of the slope of at least one pair from every family
of size at least n²/q, one can select r actual successive gaps such that
every bounded integer combination controls the sum of the magnitudes
of its terms. The constants are uniform over the real slope chart. -/
theorem jamison_escape_relative_independence (r : ℕ) {c : ℝ} {q L : ℕ}
    (hl : 0 < L) (hc : c < 2) (hq : 0 < q) :
    ∃ M K N : ℕ, 0 < M ∧ 2 ≤ K ∧
    ∀ P : Finset ℂ, Wiring.Regular P →
      N ≤ P.card → ((lines P).card:ℝ) ≤ c*P.card → ¬Chief P 2 →
      ∀ E ⊆ Sectors.pairs P, P.card^2 ≤ q*E.card →
        ∃ e ∈ E, ∃ p : Fin r → ℕ,
          (∀ j, p j+1 < (slopeSet P).card ∧ tick P e.1 e.2 ≤ p j+M ∧
            p j < tick P e.1 e.2+M) ∧
          ∀ m : Fin r → ℤ, (∀ j, |m j| ≤ (L:ℤ)) →
            ∑ j, |(m j:ℝ)*(dir (slopeSet P) (p j+1)-dir (slopeSet P) (p j))| ≤
              (K:ℝ)*|∑ j, (m j:ℝ)*(dir (slopeSet P) (p j+1)-dir (slopeSet P) (p j))| := by
  obtain ⟨M,K,N,hM,hK,h⟩ := all_pairs r hl hc hq
  refine ⟨M,K,N,hM,hK,fun P hp hn hm h₀ E he hw => ?_⟩
  change ∃ e ∈ E, Good (slopeSet P) (angle e) r L M K
  by_contra! hf
  exact hw.not_gt (h P hp hn hm h₀ E he hf)

/-- Any r proposed real values have relative error greater than 1/K
on at least n/K successive gaps in the complete slope sequence.
The list and all its scales may depend on the configuration. -/
theorem jamison_escape_relative_gaps (r : ℕ) {c : ℝ} (hc : c < 2) :
    ∃ K N : ℕ, 2 ≤ K ∧
    ∀ P : Finset ℂ, Wiring.Regular P →
      N ≤ P.card → ((lines P).card:ℝ) ≤ c*P.card → ¬Chief P 2 →
      ∀ g : Fin r → ℝ, P.card ≤ K*((range ((slopeSet P).card-1)).filter fun i =>
        ∀ j, delta (slopeSet P) i < (K:ℝ)*|delta (slopeSet P) i-g j|).card := by
  obtain ⟨K,N,hk,h⟩ := universal_lists r hc (show 0 < 4 by decide)
  refine ⟨K,N+2,hk,fun P hp hn hm h₀ g => ?_⟩
  rw [← Nat.Ico_zero_eq_range]
  apply h P hp (by omega) hm h₀ 0 _ _ (Subset.refl _) (pair_mass hp (by omega)) _ g
  intro e hx
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hx
  obtain ⟨h₃,h₄⟩ := mem_product.mp h₁
  exact ⟨Nat.zero_le _,Nat.le_sub_one_of_lt (rank_lt (slope_mem h₃ h₄ h₂))⟩

end Directions
