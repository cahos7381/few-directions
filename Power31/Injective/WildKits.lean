/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Injective.KitTangent

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average

namespace Drawing
variable {B : ℝ} {x : State B} {μ : Measure (State B)}

variable {z u : ℤ → ℝ} {i k j : ℤ}

open Bands

theorem kits [IsFiniteMeasure μ] (h : (system B).Stationary μ)
    (hi : ∀ᵐ x ∂μ, Intact x) (hp : Rich.PhysicalLaw μ (system B).timeOf) (L : ℝ) :
    ∀ᵐ x ∂μ, Adequate x L → Nonempty (Kit x L) := by
  have hd := drawn h hi hp
  obtain ⟨η,_,hs⟩ := band_law h hi L
  filter_upwards [hd,hs,Column.steady h hd L] with x hx hb hs' ha
  exact make_kit hx ha hb hs'

variable {P : ℕ → Finset ℂ} {D : ℕ} {h : Boards P B} {φ : ℕ → ℕ}
  {ν : ProbabilityMeasure (State B)}

def Rigidity (x : State B) (L : ℝ) :=
  Lift30.ClockRigidity (along x L) (whenAt x L) (joins x L)

theorem Weak.exclude_kits (e : Weak h φ ν) (hl : SlowLines P D)
    (hc : ∀ L : ℕ, ∀ᵐ x ∂((ν : Measure (State B)).restrict (system B).lone),
      Nonempty (Kit x L) → Rigidity x L) :
    ∀ᵐ x ∂(ν : Measure (State B)), ¬Injective ((system B).speed x) := by
  apply e.exclude_normal hl
  have hh : ∀ᵐ x ∂((ν : Measure (State B)).restrict (system B).lone),
      ∀ L : ℕ, Adequate x L → Nonempty (Kit x L) := ae_all_iff.mpr fun L =>
    kits e.stationary.lone e.intact (e.injective_physical hl) L
  filter_upwards [hh,ae_all_iff.mpr hc] with x ha hr
  apply Eventually.frequently
  filter_upwards [adequate_eventually x] with n hn
  obtain ⟨K⟩ := ha n hn
  exact ⟨⟨_,_,K.repair⟩,hr n ⟨K⟩⟩

end Drawing
end Directions.BandGap.Lift.Rank.Wild
