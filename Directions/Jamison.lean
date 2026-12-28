module

public import Directions.NearMinimum.WireLimit

/-!
# A four-sevenths range for the few-directions problem
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open scoped Classical
variable {P : Finset ℂ} {n m k a d : ℕ}

/-- Only an upper bound on the number of parallel classes is needed. The
order of the polygon in the conclusion is the actual number of directions. -/
theorem jamison_four_sevenths (hg : General P) (hm : (lines P).card≤P.card+k)
    (hk : 10^84*(k+10)^7≤P.card^4) :
    ∃ F : PlaneMap, P.image F ⊆ roots (lines P).card :=
  Wiring.embedded hg hk hm

theorem jamison_iff (hk : 10^84*(k+10)^7≤P.card^4) :
    General P ∧ (lines P).card=P.card+k ↔
    ∃ F : PlaneMap, P.image F ⊆ roots (P.card+k) := by
  have hn := Wiring.near.large (n:=P.card) (k:=k) hk
  unfold Wiring.span at hn
  constructor
  · rintro ⟨hg,hm⟩
    rw [←hm]
    exact jamison_four_sevenths hg hm.le hk
  rintro ⟨F,hF⟩
  obtain ⟨hg,hm,-⟩ := Wiring.dense_polygon (by omega) (by omega) hF
  exact ⟨hg,hm⟩

theorem jamison_convex (hg : General P) (hm : (lines P).card≤P.card+k)
    (hk : 10^84*(k+10)^7≤P.card^4) : ∀ p∈P, Vertex P p := by
  obtain ⟨F,hF⟩ := jamison_four_sevenths hg hm hk
  have hn := Wiring.near.large (n:=P.card) (k:=k) hk
  unfold Wiring.span at hn
  obtain ⟨p,hp,q,hq,hpq⟩ := one_lt_card.mp (show 1<P.card by omega)
  have he : 0<(lines P).card := card_pos.mpr
    ⟨_,mem_image_of_mem _ (show (p,q)∈P.offDiag from mem_offDiag.mpr ⟨hp,hq,hpq⟩)⟩
  exact (Wiring.dense_polygon he (by omega) hF).2.2

/-- All geometry and all parameters here use only Mathlib definitions. -/
theorem jamison_statement (hn : P.card=n) (hk : 10^84*(k+10)^7≤n^4) :
    ((∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → x ≠ z → y ≠ z →
       ¬Collinear ℝ ({x, y, z} : Set ℂ)) ∧
      {L : Submodule ℝ ℂ | ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧
        L = Submodule.span ℝ ({x-y} : Set ℂ)}.ncard = n+k) ↔
      ∃ F : ℂ ≃ᵃ[ℝ] ℂ, ∀ x∈P, F x ^ (n+k) = 1 := by
  subst n
  have hl := Wiring.near.large (n:=P.card) (k:=k) hk
  unfold Wiring.span at hl
  have hm : 0<P.card+k := by omega
  rw [lines_as_set,Set.ncard_coe_finset]
  simpa only [General,image_subset_iff,mem_roots hm] using jamison_iff (P:=P) (k:=k) hk

/-- This stronger range explicitly assumes the five-parameter incidence bound. -/
theorem jamison_five_parameter (h : Views.Rich.FiveParameter) (hd : 0<d) (ha : 17*a<11*d) :
    ∃ N : ℕ, 0<N ∧ ∀ (P : Finset ℂ) (k : ℕ), N≤P.card → k^d≤P.card^a →
      General P → (lines P).card≤P.card+k →
      ∃ F : PlaneMap, P.image F ⊆ roots (lines P).card := Wiring.limit h hd ha

end Directions
