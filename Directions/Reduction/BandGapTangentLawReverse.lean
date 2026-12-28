module

public import Directions.Reduction.BandGapTangentLaw

/-!
# The compact graph criterion is equivalent to diffuseness of the conditional law
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter
open scoped Topology

open Wiring Wiring.Sectors

variable {K : Set (ℂ × ℂ)} {e f : ℂ × ℂ} {r δ : ℝ}

variable {μ : Measure ℂ} [IsProbabilityMeasure μ]
variable {P : ℕ → Finset ℂ} {B : ℝ}

open TopologicalSpace

variable {κ : (ℂ × ℂ) → Measure ℂ} {ν : Measure (ℂ × ℂ)} {θ : ENNReal}

/-- The graph of the reconstruction problem, with the conditioning variables retained. -/
def dataGraph (K : Set (ℂ × ℂ)) :=
  {u : (ℂ × ℂ) × ℂ | (u.1.1,u.2) ∈ K ∧ code (u.2-u.1.1) = u.1.2}

theorem graph_measurable (hk : IsCompact K) : MeasurableSet (dataGraph K) :=
  ((measurable_fst.fst.prodMk measurable_snd) hk.isClosed.measurableSet).inter
    (measurableSet_eq_fun (code_measurable.comp (measurable_snd.sub measurable_fst.fst))
      measurable_fst.snd)

theorem graph_zero (ho : Observable K) (u : ℂ × ℂ)
    (m : Measure ℂ) [NullSingletonClass m] :
    m (Prod.mk u ⁻¹' dataGraph K) = 0 := by
  rcases (Prod.mk u ⁻¹' dataGraph K).eq_empty_or_nonempty with h|⟨q,hq⟩
  · rw [h,measure_empty]
  apply measure_mono_null _ (measure_singleton q)
  intro z hz
  exact ho.2 _ hz.1 _ hq.1 rfl (hz.2.trans hq.2.symm)

omit [IsProbabilityMeasure μ] in
theorem no_reconstruction_of_law (h : ViewLaw μ ν κ)
    (ha : ∀ᵐ u ∂ν, NullSingletonClass (κ u)) : NoReconstruction μ := by
  intro K hk ho
  have he : K = observation ⁻¹' dataGraph K := by
    ext e
    change e ∈ K ↔ ((e.1,e.2) ∈ K ∧ code (e.2-e.1) = code (e.2-e.1))
    simp
  rw [he, h.disintegrate _ (graph_measurable hk)]
  apply (lintegral_eq_zero_iff (h.sections _ (graph_measurable hk))).mpr
  filter_upwards [ha] with u hu
  exact graph_zero ho u (κ u)

theorem law_iff [NullSingletonClass μ] (h : ViewLaw μ ν κ) :
    (∀ᵐ u ∂ν, NullSingletonClass (κ u)) ↔ NoReconstruction μ :=
  ⟨no_reconstruction_of_law h, law_diffuse h⟩

theorem two_limits_of_law [NullSingletonClass μ]
    (hl : EmpiricalLimit P μ) (hn : ∀ i, Isotropic (P i))
    (hdiam : ∀ i, ∀ p ∈ P i, ∀ z ∈ P i, ‖p-z‖ ≤ B)
    (h : ViewLaw μ ν κ) (ha : ∀ᵐ u ∂ν, NullSingletonClass (κ u)) :
    ∀ᵐ p ∂μ, p ∈ live μ ∧ TwoLimits (live μ) p :=
  two_limits_ae hl hn hdiam (no_reconstruction_of_law h ha)

end BandGap

end Directions
