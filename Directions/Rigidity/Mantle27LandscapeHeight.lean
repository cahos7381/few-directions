module

public import Directions.Rigidity.Mantle27LandscapeBound

/-!
# Verifying the real-trace hypotheses for the projected energy
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle


open Plex Real
variable {μ : Measure ℂ} [IsFiniteMeasure μ] {σ : Measure ℝ} [IsFiniteMeasure σ]
  {s h L B : ℝ} {p q z w : ℂ}
variable {A D f g : ℂ → ℝ} {b : ℝ} {F : ℂ → ℂ} {r : ℕ → ℂ → ℝ}

variable {V : Set ℝ} {T : ℝ}

def regularSlopes (σ : Measure ℝ) := {s | ∃ L, BoxData σ s L}

theorem measurable_regularSlopes (σ : Measure ℝ) [IsFiniteMeasure σ] :
    MeasurableSet (regularSlopes σ) := by
  apply measurableSet_boxData (fun _ => σ) id
  intro a
  have hm : Measurable (Function.uncurry (fun s d : ℝ => boxKernel a (s-d))) := by
    unfold Function.uncurry boxKernel
    apply Measurable.ite (measurableSet_le (by fun_prop) measurable_const)
      measurable_const measurable_const
  simp_rw [← boxMean_integral]
  exact hm.stronglyMeasurable.integral_prod_right.measurable

theorem Landscape.vertical (hl : Landscape μ A D b B F r) (s : ℝ) (T : ℝ) :
    ContinuousOn (liftedValue μ A D F r s) (Ioo (0:ℝ) T) := by
  intro h hh
  exact ((hl.continuousAt (liftZ_nonreal s hh.1)).comp
    (show Continuous (liftZ s) by unfold liftZ; fun_prop).continuousAt).continuousWithinAt

theorem Landscape.horizontal (hl : Landscape μ A D b B F r) (hh : 0 < h) :
    Continuous (fun s => liftedValue μ A D F r s h) := by
  rw [continuous_iff_continuousAt]
  intro s
  exact (hl.continuousAt (liftZ_nonreal s hh)).comp (f := fun t => liftZ t h)
    (show Continuous (fun t => liftZ t h) by unfold liftZ; fun_prop).continuousAt

theorem Landscape.heightBounds (hl : Landscape μ A D b B F r)
    (hv : ∀ᵐ p ∂μ, seen μ univ p ≤ σ) (hq : Quiet F B V)
    (hc : IsCompact V) (ht : 0 < T) :
    HeightBounds (liftedValue μ A D F r) σ (V ∩ regularSlopes σ) (2*π*b) T := by
  refine ⟨ht,hl.lifted.of_uncurry_right,?_,fun x _ => hl.vertical x T,?_⟩
  · intro h hh
    have hn := hl.horizontal hh.1
    exact ⟨hn.measurable,(hn.continuousOn.integrableOn_compact hc).mono_set inter_subset_left⟩
  obtain ⟨e,he,h⟩ := hq.error
  refine ⟨fun t => e t * μ.real univ,by simpa using he.mul_const (μ.real univ),?_⟩
  filter_upwards [h] with t ht
  refine ⟨mul_nonneg ht.1 measureReal_nonneg,?_⟩
  rintro s ⟨hs,_,hd⟩ a ha
  exact hl.value_bounds hv hd ha.1 (ht.2 s hs a ha)

end Directions.Mantle
