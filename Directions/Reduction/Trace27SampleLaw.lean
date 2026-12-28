module

public import Directions.Reduction.Trace27Unweight

/-!
# A global edge law supplies the sampled identities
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

def draw (B : ℝ × ℝ → Measure ℝ) (s h : ℝ) (E : Set ℝ) :=
  (admissible Eᶜ).indicator B ∘ dilation s h

def rows (B : ℝ × ℝ → Measure ℝ) (s : ℝ) (r : ℕ → ℝ) (A : ℕ → Set ℝ)
    (j : ℕ) := draw B s (r j) (A j)

instance finite_draw [∀ z, IsFiniteMeasure (B z)] (s h : ℝ) (E : Set ℝ) (z : ℝ × ℝ) :
    IsFiniteMeasure (draw B s h E z) := by
  rw [draw,Function.comp_apply]
  by_cases hz : dilation s h z ∈ admissible Eᶜ
  · rw [indicator_of_mem hz]
    infer_instance
  · rw [indicator_of_notMem hz]
    infer_instance

instance finite_rows [∀ z, IsFiniteMeasure (B z)] (s : ℝ) (r : ℕ → ℝ)
    (A : ℕ → Set ℝ) (j : ℕ) (z : ℝ × ℝ) : IsFiniteMeasure (rows B s r A j z) :=
  finite_draw _ _ _ _

theorem draw_read (B : ℝ × ℝ → Measure ℝ) (s h : ℝ) (E : Set ℝ) (U : Set (ℝ × ℝ)) :
    (fun z => squareRead U (draw B s h E z)) = sliceRead B U E ∘ dilation s h := by
  ext z
  rw [draw,Function.comp_apply,Function.comp_apply,sliceRead]
  by_cases hz : dilation s h z ∈ admissible Eᶜ
  · rw [indicator_of_mem hz,indicator_of_mem hz]
  · rw [indicator_of_notMem hz,indicator_of_notMem hz]
    simp [squareRead]

theorem EdgeLaw.draw_integral [IsFiniteMeasure ρ] [∀ z, IsFiniteMeasure (B z)]
    (hl : EdgeLaw ρ B G) (hb : Measurable B) (hm : MeasurableSet G)
    (he : MeasurableSet E) (ha : accepted s h E ⊆ admissible G) (hh : 0 < h)
    (hu : MeasurableSet U) (hd : 0 < d) (hg : Gap d U) :
    Integrable (fun z => squareRead U (draw B s h E z)) sampleSpace ∧
    (∫ z,squareRead U (draw B s h E z) ∂sampleSpace) = trimmed ρ s 0 U h E := by
  have hread := sliceRead_meas hb hu he
  have hwe := hl.remove hm he ha hu hd hg
  have hf : Integrable (sliceRead B U E) (parameterArea.restrict (square s h)) := by
    have hi := (kept_int (ρ := ρ) s 0 h hu hd hg he).lintegral_lt_top
    rw [← hwe] at hi
    apply (integrable_toReal_of_lintegral_ne_top hread.ennreal_ofReal.aemeasurable hi.ne).congr
    exact ae_of_all _ fun z => ENNReal.toReal_ofReal (sliceRead_nn B U E z)
  rw [draw_read]
  constructor
  · apply Integrable.comp_measurable _ (dilation_meas s h)
    rw [dilation_law s hh]
    exact hf.smul_measure (by finiteness)
  · rw [Function.comp_def,← integral_map (dilation_meas s h).aemeasurable
      hread.aestronglyMeasurable, dilation_law s hh,integral_smul_measure,
      ENNReal.toReal_ofReal (by positivity),smul_eq_mul,inv_mul_eq_div,trimmed]
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (sliceRead_nn B U E))
      hread.aestronglyMeasurable,integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ (kept_nn s 0 h U E)) (kept_meas _ _ _ hu he).aestronglyMeasurable,hwe]

theorem EdgeLaw.sampled [IsFiniteMeasure ρ] [∀ z, IsFiniteMeasure (B z)]
    (hl : EdgeLaw ρ B G) (hb : Measurable B) (hm : MeasurableSet G)
    {r : ℕ → ℝ} {A : ℕ → Set ℝ} (he : ∀ j, MeasurableSet (A j))
    (ha : ∀ j, accepted s (r j) (A j) ⊆ admissible G) (hh : ∀ j, 0 < r j) :
    Sampled sampleSpace (rows B s r A) ρ s 0 r A := by
  rintro U hu ⟨d,hd,hg⟩ j
  exact hl.draw_integral hb hm (he j) (ha j) (hh j) hu hd hg

end Chord

end Trace
end Directions
