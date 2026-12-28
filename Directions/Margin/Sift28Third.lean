module

public import Directions.Margin.Sift28Dichotomy
public import Directions.Margin.Sift28Screen
public import Directions.Margin.JamisonOpenAngle
public import Directions.Margin.JamisonMarkedTests

/-!
# One third of the marked fraction must fit inside the direction surplus
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace BandGap.Sift

open MeasureTheory Filter Wiring Wiring.Sectors
open scoped Classical Topology ENNReal
variable {P A Q : ℕ → Finset ℂ} {μ ν Λ : Measure ℂ} {δ : ℕ → ℝ}
variable {B c D C α : ℝ}


theorem sub_ratio {S T : Finset ℂ} (hs : T ⊆ S) (hc : 0 ≤ c) (hd : (S.card:ℝ) ≤ D*T.card)
    (hm : ((lines S).card:ℝ) ≤ c * S.card) :
    ((lines T).card:ℝ) ≤ (c*D) * T.card := by
  have hle : (lines T).card ≤ (lines S).card := by
    rw [card_lines,card_lines]
    exact card_le_card (codes_mono hs)
  exact (Nat.cast_le.mpr hle).trans
    (hm.trans ((mul_le_mul_of_nonneg_left hd hc).trans_eq (mul_assoc ..).symm))

theorem third [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (h : Tint.Admission P A μ δ B c D)
    (hg : ∀ i, General (A i)) (hs : Tendsto (fun i => (A i).card) atTop atTop)
    (hl : ∀ p d, μ (rayLine p d) = 0) (hn : NoReconstruction μ) :
    1/3 ≤ (2*c-3)*D := by
  have hm := fun i => sub_ratio (h.sub i) (show 0 ≤ c by linarith [h.threshold])
    (h.many i) (h.ratio i)
  obtain ⟨Z,hz,hu,he⟩ := OpenAngle28.planar hg
    (fun i => card_pos.mpr (h.positive i)) hs
    (fun i x hx => h.bounded i x (h.sub i hx)) hm h.weak hl hn
  have hq := Tint.marked_test h hu hz
  change Tint.total μ Z = -(1/3) at he
  rwa [he,neg_neg] at hq

end BandGap.Sift

end Directions
