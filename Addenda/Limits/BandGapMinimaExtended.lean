module

public import Directions.Rigidity.TideCarried

/-!
# The extended logarithmic potential and attained real minima
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter Metric
open scoped Topology ENNReal

variable {μ ν : Measure ℂ} {p z w : ℂ} {r R A c e : ℝ} {K E S : Set ℂ}


/-- Extended logarithmic potential. For compactly supported finite measures the
positive part is integrable. A point mass or a divergent negative part gives bottom. -/
def extendedPlaneLog (μ : Measure ℂ) (p : ℂ) : WithBot ℝ :=
  if LogRegular μ p then (planeLog μ p : WithBot ℝ) else ⊥

def globalMinimum (μ : Measure ℂ) (p : ℂ) : Prop :=
  ∀ z : ℂ, extendedPlaneLog μ p ≤ extendedPlaneLog μ z

theorem extended_eq_value (h : LogRegular μ p) :
    extendedPlaneLog μ p = (planeLog μ p : WithBot ℝ) := by
  exact ite_eq_left h

theorem extended_ne_bot : extendedPlaneLog μ p ≠ ⊥ ↔ LogRegular μ p := by
  unfold extendedPlaneLog
  split
  · exact iff_of_true WithBot.coe_ne_bot (by assumption)
  simp_all

theorem extended_eq_bot : extendedPlaneLog μ p = ⊥ ↔ ¬ LogRegular μ p := by
  exact not_iff_not.mp (by simp only [ne_eq,not_not,← extended_ne_bot])

theorem all_regular_of_minimum (hm : globalMinimum μ p) (hp : LogRegular μ p) :
    ∀ z, LogRegular μ z := by
  intro z
  apply extended_ne_bot.mp
  exact ne_bot_of_le_ne_bot (extended_ne_bot.mpr hp) (hm z)

theorem minimum_iff_plane (hz : ∀ z, LogRegular μ z) :
    globalMinimum μ p ↔ ∀ z, planeLog μ p ≤ planeLog μ z := by
  simp only [globalMinimum,extended_eq_value (hz _),WithBot.coe_le_coe]

theorem minimum_iff_level (hz : ∀ z, LogRegular μ z)
    (hf : ∀ z, e ≤ planeLog μ z) (ha : ∃ z, planeLog μ z = e) :
    globalMinimum μ p ↔ planeLog μ p = e := by
  obtain ⟨q,hq⟩ := ha
  rw [minimum_iff_plane hz]
  exact ⟨fun h => le_antisymm ((h q).trans_eq hq) (hf p),
    fun h z => h.trans_le (hf z)⟩

end BandGap

end Directions
