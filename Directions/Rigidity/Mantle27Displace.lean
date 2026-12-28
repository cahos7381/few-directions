module

public import Directions.Rigidity.Mantle27Travel

/-!
# Exact integration of the translated potential and level-set terms
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle

variable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} [IsFiniteMeasure ρ]
  {u v : Ω → ℝ} {F φ : ℝ → ℝ} {K : ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]

variable {E : Set ℝ} {t : ℝ}

def movedMean (u v : Ω → ℝ) (μ : Measure ℝ) (φ : ℝ → ℝ) (t : ℝ) (p : Ω × ℝ) :=
  v p.1 * travel u φ t (fun w x => slopeMean μ x (t*v w)) p

def movedMass (u v : Ω → ℝ) (E : Set ℝ) (φ : ℝ → ℝ) (t : ℝ) (p : Ω × ℝ) :=
  v p.1 * travel u φ t (fun _ => E.indicator (fun _ => 1)) p

theorem Sweep.mean_int (hs : Sweep ρ u v) (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hf : FlatTest φ K) (ht : 0 < t) :
    Integrable (movedMean u v μ φ t) (ρ.prod volume) :=
  (hs.travel_kernel μ hf ht).bdd_mul
    (hs.second.comp measurable_fst).aestronglyMeasurable
    (Measure.quasiMeasurePreserving_fst.ae hs.abs_second)

theorem Sweep.mass_int (hs : Sweep ρ u v) (he : MeasurableSet E)
    (hb : volume E ≠ ⊤) (hf : FlatTest φ K) (t : ℝ) :
    Integrable (movedMass u v E φ t) (ρ.prod volume) := by
  have h₁ : Integrable (E.indicator (fun _ => (1:ℝ))) :=
    (integrable_indicator_iff he).mpr (integrableOn_const hb)
  exact (hf.travel_fixed hs.first t (measurable_const.indicator he) h₁).bdd_mul
    (hs.second.comp measurable_fst).aestronglyMeasurable
    (Measure.quasiMeasurePreserving_fst.ae hs.abs_second)

theorem Sweep.mean_eval (hs : Sweep ρ u v) (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hf : FlatTest φ K) (ht : 0 < t) :
    (∫ p, movedMean u v μ φ t p ∂ρ.prod volume) =
      ∫ w, v w * kernelPush μ φ t (u w) (v w) ∂ρ := by
  rw [integral_prod _ (hs.mean_int μ hf ht)]
  simp only [movedMean,integral_const_mul,travel_move,kernelPush]

theorem Sweep.mass_eval (hs : Sweep ρ u v) (he : MeasurableSet E)
    (hb : volume E ≠ ⊤) (hf : FlatTest φ K) (t : ℝ) :
    (∫ p, movedMass u v E φ t p ∂ρ.prod volume) =
      ∫ w, v w * massPush (volume.restrict E) φ t (u w) ∂ρ := by
  rw [integral_prod _ (hs.mass_int he hb hf t)]
  refine integral_congr_ae (ae_of_all _ (fun w => ?_))
  simp only [movedMass,integral_const_mul,travel_move,massPush]
  congr 1
  rw [← integral_indicator he]
  refine integral_congr_ae (ae_of_all _ (fun x => ?_))
  by_cases hx : x ∈ E <;> simp [hx]

end Directions.Mantle
