module

public import Addenda.Configurations.ActualReal
public import Directions.Conic.JamisonCompletion

/-!
# An equivalent finite test, separately for each cardinality
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Actual

open scoped Classical
open Scale Transfer Gauge Atlas
variable {ι : Type} [Fintype ι] {f : ι → ℂ} {P Q : Finset ℂ} {a b c : ℂ} {n m : ℕ}

variable {F : PlaneMap}

theorem pullback (h : Jet.fits (P.image F)) : Jet.fits P := by
  obtain ⟨G,hG⟩ := h
  rw [card_lines_affine,image_image] at hG
  exact ⟨F.trans G,hG⟩

theorem strict_test (hn : 2<n) :
    (∀ P : Finset ℂ, P.card=n → General P → 2*(lines P).card+3<3*n → Jet.fits P) ↔
    (∀ P∈fixed n, 2*(lines P).card+3<3*n → Jet.fits P) := by
  constructor
  · exact fun h P hp => h P hp.1 hp.2.1
  intro h P he hg hm
  subst n
  have hp : policy P := ⟨hg,(show 2*(lines P).card+2<3*P.card by omega).trans_le (Tight.base _)⟩
  obtain ⟨F,hF⟩ := hp.choose hn
  exact pullback (h _ hF (by rwa [card_lines_affine]))

theorem single_test (hn : 2<n) :
    (∀ P : Finset ℂ, P.card=n → General P → 2*(lines P).card+3<3*n → Jet.fits P) ↔
    (∀ P : Finset ℂ, P.card=n → General P → algebraic P →
      2*(lines P).card+3<3*n → Jet.fits P) := by
  rw [strict_test hn]
  constructor
  · intro h P he hg _ hm
    exact (strict_test hn).mpr h P he hg hm
  exact fun h P hp => h P hp.1 hp.2.1 (fixed_algebraic hp)

end Actual

end Directions
