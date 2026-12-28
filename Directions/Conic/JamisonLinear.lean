module

public import Directions.Conic.WireLinear

/-!
# A linear range for Jamison's few-directions conjecture
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open scoped Classical
variable {P : Finset ℂ} {n m k : ℕ}

/-- An arbitrary planar set in general position with at most n+k directions
in this range embeds in an affine regular polygon of its actual direction count. -/
theorem jamison_linear (hg : General P) (hm : (lines P).card≤P.card+k)
    (hk : 10^25*(k+10)≤P.card) :
    ∃ F : PlaneMap, P.image F ⊆ roots (lines P).card :=
  Wiring.linear_range hg hm hk

theorem jamison_linear_iff (hk : 10^25*(k+10)≤P.card) :
    General P ∧ (lines P).card=P.card+k ↔
    ∃ F : PlaneMap, P.image F ⊆ roots (P.card+k) := by
  constructor
  · rintro ⟨hg,hm⟩
    rw [←hm]
    exact jamison_linear hg hm.le hk
  rintro ⟨F,hF⟩
  obtain ⟨hg,hm,-⟩ := Wiring.dense_polygon (by omega) (by omega) hF
  exact ⟨hg,hm⟩

theorem jamison_linear_convex (hg : General P) (hm : (lines P).card≤P.card+k)
    (hk : 10^25*(k+10)≤P.card) : ∀ p∈P, Vertex P p := by
  obtain ⟨F,hF⟩ := jamison_linear hg hm hk
  obtain ⟨p,hp,q,hq,hpq⟩ := one_lt_card.mp (show 1<P.card by omega)
  have he : 0<(lines P).card := card_pos.mpr
    ⟨_,mem_image_of_mem _ (show (p,q)∈P.offDiag from mem_offDiag.mpr ⟨hp,hq,hpq⟩)⟩
  exact (Wiring.dense_polygon he (by omega) hF).2.2

/-- All geometry and all parameters here use only Mathlib definitions. -/
theorem jamison_linear_statement (hn : P.card=n) (hk : 10^25*(k+10)≤n) :
    ((∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → x ≠ z → y ≠ z →
       ¬Collinear ℝ ({x, y, z} : Set ℂ)) ∧
      {L : Submodule ℝ ℂ | ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧
        L = Submodule.span ℝ ({x-y} : Set ℂ)}.ncard = n+k) ↔
      ∃ F : ℂ ≃ᵃ[ℝ] ℂ, ∀ x∈P, F x ^ (n+k) = 1 := by
  subst n
  have hm : 0<P.card+k := by omega
  rw [lines_as_set,Set.ncard_coe_finset]
  simpa only [General,image_subset_iff,mem_roots hm] using jamison_linear_iff (P:=P) (k:=k) hk

/-- Multiplicative form with a fixed absolute positive tolerance. -/
theorem jamison_fraction (hg : General P) (hn : 2*10^26≤P.card)
    (hm : 2*10^25*(lines P).card≤(2*10^25+1)*P.card) :
    ∃ F : PlaneMap, P.image F ⊆ roots (lines P).card :=
  jamison_linear (k:=(lines P).card-P.card) hg (by omega) (by omega)

/-- Multiplicative form in Mathlib vocabulary, allowing a direction count
specified directly without a nonnegative excess parameter. -/
theorem jamison_fraction_statement (hn : 2*10^26≤P.card) (hp : 0<m)
    (hm : 2*10^25*m≤(2*10^25+1)*P.card) :
    ((∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → x ≠ z → y ≠ z →
       ¬Collinear ℝ ({x, y, z} : Set ℂ)) ∧
      {L : Submodule ℝ ℂ | ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧
        L = Submodule.span ℝ ({x-y} : Set ℂ)}.ncard = m) ↔
      ∃ F : ℂ ≃ᵃ[ℝ] ℂ, ∀ x∈P, F x ^ m = 1 := by
  rw [lines_as_set,Set.ncard_coe_finset]
  suffices General P ∧ (lines P).card=m ↔
      ∃ F : PlaneMap, P.image F ⊆ roots m by
    simpa only [General,image_subset_iff,mem_roots hp] using this
  constructor
  · rintro ⟨hg,rfl⟩
    exact jamison_fraction hg hn hm
  rintro ⟨F,hF⟩
  obtain ⟨hg,he,_⟩ := Wiring.dense_polygon hp (by omega) hF
  exact ⟨hg,he⟩

end Directions
