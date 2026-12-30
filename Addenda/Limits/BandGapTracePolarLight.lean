module

public import Addenda.Limits.BandGapTracePolarVertical

/-!
# Linear mass bounds persist under a map with Lipschitz inverse
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter Metric Wolff
open scoped Topology ENNReal

variable {μ : Measure ℂ} {p z w x y c : ℂ} {r t d R M A δ ε : ℝ}
    {K E S T : Set ℂ} {f : ℂ → ℂ}

variable {b g : ℂ → ℝ} {B : ℝ}

variable {C H : ℝ}

variable {u v : ℂ → ℝ} {D L : ℝ} {h : ℂ → ℂ}

variable {a : ℂ} {ρ : ℝ}

variable {F : ℂ × ℂ → ℂ} {q : ℂ × ℂ} {n : ℕ}
open scoped ContDiff

variable {φ : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)}


theorem uniform_light_total [IsFiniteMeasure μ] (hl : uniformLight μ E) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ p ∈ E, ∀ r : ℝ, 0 < r → μ.real (closedBall p r) ≤ A * r := by
  obtain ⟨R,hR,ha⟩ := hl 1 one_pos
  let A := max 1 (μ.real Set.univ / R)
  have hp : 1 ≤ A := le_max_left ..
  refine ⟨A,zero_le_one.trans hp,fun p hm r hr => ?_⟩
  rcases le_total r R with hs|hs
  · exact (ha p hm r hr hs).trans (mul_le_mul_of_nonneg_right hp hr.le)
  have hq : μ.real Set.univ ≤ A * R := (div_le_iff₀ hR).mp (le_max_right ..)
  exact (measureReal_mono (Set.subset_univ _)).trans
    (hq.trans (mul_le_mul_of_nonneg_left hs (zero_le_one.trans hp)))

theorem light_image_upper [IsFiniteMeasure μ] (hg : Measurable h) (hE : MeasurableSet E)
    (ha : ∀ p ∈ E, ∀ r : ℝ, 0 < r → μ.real (closedBall p r) ≤ A * r) (hL : 0 < L)
    (hl : ∀ x ∈ E, ∀ y ∈ E, dist x y ≤ L * dist (h x) (h y)) (hp : p ∈ E) :
    lightUntil ((μ.restrict E).map h) (h p) (A*L) 1 := by
  intro r hr _
  rw [measureReal_def,Measure.map_apply hg measurableSet_closedBall,Measure.restrict_apply' hE,
    mul_assoc]
  refine le_trans ?_ (ha p hp (L*r) (mul_pos hL hr))
  refine measureReal_mono ?_
  rintro y ⟨hy,he⟩
  exact mem_closedBall.mpr ((hl y he p hp).trans
    (mul_le_mul_of_nonneg_left (mem_closedBall.mp hy) hL.le))

theorem light_log_upper [IsFiniteMeasure μ] (hA : 0 ≤ A) (hh : lightUntil μ p A 1) :
    negativeLogMass μ p ≤ ENNReal.ofReal A := by
  rw [negative_mass_ring (light_null_point hh hA one_pos),
    ← ofReal_integral_eq_lintegral_ofReal (light_ring_integrable hh hA one_pos)
      (ae_of_all _ (ring_one_nonnegative p))]
  apply ENNReal.ofReal_le_ofReal
  simpa only [mul_one] using light_near hh hA one_pos le_rfl

theorem light_image_nonpolar [IsFiniteMeasure μ] (hc : IsCompact E) (hp : 0 < μ E)
    (hl : uniformLight μ E) (hg : Measurable h) (hv : ContinuousOn h E) (hL : 0 < L)
    (ha : ∀ x ∈ E, ∀ y ∈ E, dist x y ≤ L * dist (h x) (h y)) :
    ¬ logPolar (h '' E) := by
  have hi := hc.image_of_continuousOn hv
  have hu : ∀ᵐ w ∂(μ.restrict E).map h, w ∈ h '' E := by
    rw [ae_map_iff (p := fun w => w ∈ h '' E) hg.aemeasurable hi.measurableSet]
    exact (ae_restrict_mem hc.measurableSet).mono fun _ h => Set.mem_image_of_mem _ h
  have hw : 0 < (μ.restrict E).map h Set.univ := by
    rw [Measure.map_apply hg MeasurableSet.univ,Set.preimage_univ,Measure.restrict_apply_univ]
    exact hp
  obtain ⟨A,hA,hm⟩ := uniform_light_total hl
  refine nonpolar_of_supported _ hw hi hu (ENNReal.ofReal_ne_top (r := A*L)) ?_
  rintro _ ⟨p,hp,rfl⟩
  exact light_log_upper (mul_nonneg hA hL.le)
    (light_image_upper hg hc.measurableSet hm hL ha hp)

end BandGap

end Directions
