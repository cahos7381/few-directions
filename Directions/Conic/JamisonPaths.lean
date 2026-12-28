module

public import Directions.Conic.WireCube

/-!
# A two-thirds range for the few-directions problem
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open scoped Classical
variable {P : Finset ℂ} {n m k a d : ℕ}

/-- Better constants at large sizes, using only the path argument. -/
theorem jamison_path_range (hg : General P) (hm : (lines P).card≤P.card+k)
    (hn : 10^38≤P.card) (hk : 10^34*(k+10)^3≤P.card^2) :
    ∃ F : PlaneMap, P.image F ⊆ roots (lines P).card :=
  Wiring.path_range hg hm hn hk

/-- Only an upper bound on the number of parallel classes is needed. The
order of the polygon in the conclusion is the actual number of directions. -/
theorem jamison_two_thirds (hg : General P) (hm : (lines P).card≤P.card+k)
    (hk : 10^48*(k+10)^3≤P.card^2) :
    ∃ F : PlaneMap, P.image F ⊆ roots (lines P).card := by
  rcases Wiring.tight.split (n:=P.card) (k:=k) hk with h|⟨hn,he⟩
  · exact jamison_four_sevenths hg hm h
  exact jamison_path_range hg hm hn he

theorem jamison_two_thirds_iff (hk : 10^48*(k+10)^3≤P.card^2) :
    General P ∧ (lines P).card=P.card+k ↔
    ∃ F : PlaneMap, P.image F ⊆ roots (P.card+k) := by
  have hn := Wiring.tight.large (n:=P.card) (k:=k) hk
  constructor
  · rintro ⟨hg,hm⟩
    rw [←hm]
    exact jamison_two_thirds hg hm.le hk
  rintro ⟨F,hF⟩
  obtain ⟨hg,hm,-⟩ := Wiring.dense_polygon (by omega) (by omega) hF
  exact ⟨hg,hm⟩

theorem jamison_two_thirds_convex (hg : General P) (hm : (lines P).card≤P.card+k)
    (hk : 10^48*(k+10)^3≤P.card^2) : ∀ p∈P, Vertex P p := by
  obtain ⟨F,hF⟩ := jamison_two_thirds hg hm hk
  have hn := Wiring.tight.large (n:=P.card) (k:=k) hk
  obtain ⟨p,hp,q,hq,hpq⟩ := one_lt_card.mp (show 1<P.card by omega)
  have he : 0<(lines P).card := card_pos.mpr
    ⟨_,mem_image_of_mem _ (show (p,q)∈P.offDiag from mem_offDiag.mpr ⟨hp,hq,hpq⟩)⟩
  exact (Wiring.dense_polygon he (by omega) hF).2.2

/-- All geometry and all parameters here use only Mathlib definitions. -/
theorem jamison_two_thirds_statement (hn : P.card=n) (hk : 10^48*(k+10)^3≤n^2) :
    ((∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → x ≠ z → y ≠ z →
       ¬Collinear ℝ ({x, y, z} : Set ℂ)) ∧
      {L : Submodule ℝ ℂ | ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧
        L = Submodule.span ℝ ({x-y} : Set ℂ)}.ncard = n+k) ↔
      ∃ F : ℂ ≃ᵃ[ℝ] ℂ, ∀ x∈P, F x ^ (n+k) = 1 := by
  subst n
  have hl := Wiring.tight.large (n:=P.card) (k:=k) hk
  have hm : 0<P.card+k := by omega
  rw [lines_as_set,Set.ncard_coe_finset]
  simpa only [General,image_subset_iff,mem_roots hm] using jamison_two_thirds_iff (P:=P) (k:=k) hk

end Directions
