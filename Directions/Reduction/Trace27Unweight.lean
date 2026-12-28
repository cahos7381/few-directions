module

public import Directions.Reduction.Trace27Law

/-!
# Removing the distance factor in a separated edge identity
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

namespace Chord

open Filter

variable {ρ : Measure (ℝ × ℝ)} {B : ℝ × ℝ → Measure ℝ} {s h d : ℝ}
    {G E : Set ℝ} {U : Set (ℝ × ℝ)}

def sliceRead (B : ℝ × ℝ → Measure ℝ) (U : Set (ℝ × ℝ)) (E : Set ℝ) :=
  (admissible Eᶜ).indicator (fun z => squareRead U (B z))

theorem kept_meas (s b h : ℝ) (hu : MeasurableSet U) (he : MeasurableSet E) :
    Measurable (kept s b h U E) :=
  (physical_measurable s b h hu).indicator (measurable_direction he.compl)

theorem kept_nn (s b h : ℝ) (U : Set (ℝ × ℝ)) (E : Set ℝ) (p : Pair) :
    0 ≤ kept s b h U E p := indicator_nonneg (fun _ _ => physical_nn _ _ _ _ _) p

theorem sliceRead_nn (B : ℝ × ℝ → Measure ℝ) (U : Set (ℝ × ℝ))
    (E : Set ℝ) (z : ℝ × ℝ) : 0 ≤ sliceRead B U E z :=
  indicator_nonneg (fun _ _ => measureReal_nonneg) z

theorem sliceRead_meas [∀ z, IsFiniteMeasure (B z)] (hb : Measurable B)
    (hu : MeasurableSet U) (he : MeasurableSet E) : Measurable (sliceRead B U E) :=
  ((Measure.measurable_coe hu).comp (measurable_square hb)).ennreal_toReal.indicator
    (measurable_fst he.compl)

theorem kept_int [IsFiniteMeasure ρ] (s b h : ℝ) (hu : MeasurableSet U) (hd : 0 < d)
    (hg : Gap d U) (he : MeasurableSet E) :
    Integrable (kept s b h U E) (ρ.prod ρ) :=
  (bounded_integrable (physical_measurable s b h hu) (physical_nn _ _ _ _)
    (physical_le hd hg s b h)).indicator (measurable_direction he.compl)

theorem EdgeLaw.remove [∀ z, IsFiniteMeasure (B z)]
    (hl : EdgeLaw ρ B G) (hm : MeasurableSet G) (he : MeasurableSet E)
    (ha : accepted s h E ⊆ admissible G)
    (hu : MeasurableSet U) (hd : 0 < d) (hg : Gap d U) :
    (∫⁻ z in square s h, ENNReal.ofReal (sliceRead B U E z) ∂parameterArea) =
      ∫⁻ p, ENNReal.ofReal (kept s 0 h U E p) ∂ρ.prod ρ := by
  have hw := hl _ (inverse_meas s h he hu)
  simp_rw [inverse_original,inverse_slice s h E hu hd hg] at hw
  rw [← lintegral_indicator (measurable_direction hm),
    ← lintegral_indicator (show MeasurableSet (admissible G) from measurable_fst hm)] at hw
  rw [← lintegral_indicator (square_meas s h)]
  calc
    _ = ∫⁻ z, (admissible G).indicator ((accepted s h E).indicator
          (fun z => ((B z).prod (B z)) U)) z ∂parameterArea := by
      apply lintegral_congr
      intro z
      by_cases hz : z ∈ accepted s h E
      · rw [indicator_of_mem hz.1,sliceRead,indicator_of_mem hz.2,indicator_of_mem (ha hz),
          indicator_of_mem hz,squareRead,Measure.real,ENNReal.ofReal_toReal (by finiteness)]
      · have h₁ : (accepted s h E).indicator (fun z => ((B z).prod (B z)) U) z = 0 :=
          indicator_of_notMem hz _
        have h₂ : (admissible G).indicator ((accepted s h E).indicator
            (fun z => ((B z).prod (B z)) U)) z = 0 := by
          by_cases hg' : z ∈ admissible G
          · rw [indicator_of_mem hg',h₁]
          · rw [indicator_of_notMem hg']
        rw [h₂]
        by_cases hs : z ∈ square s h
        · have hn : z ∉ admissible Eᶜ := fun h' => hz ⟨hs,h'⟩
          rw [indicator_of_mem hs,sliceRead,indicator_of_notMem hn,ENNReal.ofReal_zero]
        · rw [indicator_of_notMem hs]
    _ = _ := by
      rw [← hw]
      apply lintegral_congr
      intro p
      by_cases hp : direction p ∈ G
      · rw [indicator_of_mem (show p ∈ direction ⁻¹' G from hp)]
      · rw [indicator_of_notMem (show p ∉ direction ⁻¹' G from hp),← inverse_original]
        have hn : label p ∉ accepted s h E := fun h' => hp (ha h')
        rw [inverse_test,indicator_of_notMem
          (show (label p,axes p) ∉ accepted s h E ×ˢ U from fun h' => hn h'.1)]

end Chord

end Trace
end Directions
