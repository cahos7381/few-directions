/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Cyclic.StripUpper

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Levels

namespace Strip

open IntermediateField Real LocalSize Fibres
variable {A : Finset ℂ} {T : Finset Point} {p z w : Point} {q : ℂ}
variable {V : Finset ℂ}

theorem ChartData.algebraic_lower (h : ChartData T p z V) (hi : IsAlgebraic ℚ (p.2/z.2))
    {a : ℝ} (ha : a < rank T p z V*log (weightedMass (p.2/z.2))) :
    ∀ᶠ k : ℕ in atTop, ∀ A : Finset ℂ, A.card=k → a < (excess A T:ℝ)*log k/k := by
  obtain ⟨L,v,_,hi',hs⟩ := h.translations
  filter_upwards [eventually_ge_atTop 2,rank_lower h.nonzero hi ha L] with k hk hl A hA
  have hu : 2≤A.card := by omega
  exact hl hA (h.samples_move hu).1 hi' (hs A hu)

theorem ChartData.transcendental_lower (h : ChartData T p z V) (hn : ¬Flat T)
    (ht : Transcendental ℚ (p.2/z.2)) {a : ℝ} (ha : a < rank T p z V) :
    ∀ᶠ k : ℕ in atTop, ∀ A : Finset ℂ, A.card=k →
      a < (excess A T:ℝ)*log k/((k:ℝ)*log (log k)) := by
  obtain ⟨L,v,hL,hi',hs⟩ := h.translations
  filter_upwards [eventually_ge_atTop 2,free_lower (h.positive hn) hL ha]
    with k hk hl A hA
  have hu : 2≤A.card := by omega
  exact hl hA ht (h.samples_move hu).1 hi' (hs A hu)


end Strip

end Levels

end ComplexGap

end Directions.Critical
