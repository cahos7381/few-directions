module

public import Directions.Rigidity.BandGapProjectionRows

/-!
# Closed dependence of the distant-partner set on the direction and tolerance
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter Metric
open scoped Topology ENNReal

variable {μ : Measure ℂ} {γ β : Measure ℝ}
variable {A K : Set ℂ} {G : Set ℝ} {p q z : ℂ}
variable {g : ℂ → ℝ} {v w r s t u c d D ε a B M e x y : ℝ}


theorem line_height_continuous (v : ℝ) : Continuous (lineHeight v) := by
  unfold lineHeight
  fun_prop

theorem partner_closed {Y : Type} [TopologicalSpace Y]
    {P : Y → ℂ} {E H : Y → ℝ} (hK : IsCompact K) (a : ℝ)
    (hp : Continuous P) (he : Continuous E) (hh : Continuous H) :
    IsClosed {y | P y ∈ partnerRegion K a (E y) (H y)} := by
  let S : Set (Y × K) := {w | P w.1 ∈ K ∧ a ≤ |w.2.val.re-(P w.1).re| ∧
    |lineHeight (E w.1) w.2.val - lineHeight (E w.1) (P w.1)| ≤
      H w.1 * |w.2.val.re-(P w.1).re|}
  have hs : IsClosed S := by
    unfold S
    simp only [Set.ofPred_and]
    refine (hK.isClosed.preimage (hp.comp continuous_fst)).inter ?_
    unfold lineHeight
    exact (isClosed_le continuous_const (by fun_prop)).inter
      (isClosed_le (by fun_prop) (by fun_prop))
  have heq : {y | P y ∈ partnerRegion K a (E y) (H y)} = Prod.fst '' S := by
    ext y
    constructor
    · rintro ⟨hy,q,hq,h₁,h₂⟩
      exact ⟨(y,⟨q,hq⟩),⟨hy,h₁,h₂⟩,rfl⟩
    rintro ⟨⟨z,q⟩,⟨hz,h₁,h₂⟩,rfl⟩
    exact ⟨hz,q.val,q.property,h₁,h₂⟩
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  rw [heq]
  exact isClosedMap_fst_of_compactSpace S hs

theorem partner_region_closed (hK : IsCompact K) (a e u : ℝ) :
    IsClosed (partnerRegion K a e u) :=
  partner_closed hK a continuous_id continuous_const continuous_const

theorem partner_joint_closed (hK : IsCompact K) (a u : ℝ) :
    IsClosed {w : ℝ × ℂ | w.2 ∈ partnerRegion K a w.1 u} :=
  partner_closed hK a continuous_snd continuous_fst continuous_const

end BandGap

end Directions
