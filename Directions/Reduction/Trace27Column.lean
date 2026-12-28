module

public import Directions.Reduction.Trace27Singular

/-!
# Regular incidences and horizontal restrictions of slice laws
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

namespace CutKernel

open Filter Chord
open scoped Topology

variable {ρ : Measure (ℝ × ℝ)} {μ Λ : Measure ℝ} {X Y : Set ℝ} {s b R : ℝ}

def column (ρ : Measure (ℝ × ℝ)) (X : Set ℝ) :=
  ρ.restrict (Prod.fst ⁻¹' X)

instance finite_column [IsFiniteMeasure ρ] (X : Set ℝ) : IsFiniteMeasure (column ρ X) := by
  unfold column
  infer_instance

theorem column_bound (hp : HorizontalBound ρ R) (X : Set ℝ) :
    HorizontalBound (column ρ X) R := ae_restrict_of_ae hp

theorem column_slice (ho : OrdinarySlice ρ s b μ) (hx : Horizon X) :
    OrdinarySlice (column ρ X) s b (μ.restrict X) := by
  intro Y hy
  rw [measureReal_restrict_apply hy.meas]
  have he : projected (column ρ X) s Y = projected ρ s (Y ∩ X) := by
    unfold projected column
    rw [Measure.restrict_restrict (measurable_fst hy.meas),preimage_inter]
  rw [he]
  exact ho _ (hy.inter hx)

def regular (ρ : Measure (ℝ × ℝ)) (R : ℝ) :=
  {z : ℝ × ℝ | OrdinarySlice ρ z.1 (-z.2) (field ρ R z)}

theorem regular_meas (ρ : Measure (ℝ × ℝ)) [IsFiniteMeasure ρ] (R : ℝ) :
    MeasurableSet (regular ρ R) := by
  have : Countable {X | Horizon X} := horizon_countable.to_subtype
  have he : regular ρ R = ⋂ X : {X | Horizon X}, {z : ℝ × ℝ |
      DensityAt (projected ρ z.1 X.val) (-z.2) ((field ρ R z).real X.val)} := by
    ext z
    rw [mem_iInter]
    exact ⟨fun h X => h X.val X.property,fun h X hx => h ⟨X,hx⟩⟩
  rw [he]
  apply MeasurableSet.iInter
  intro X
  exact mask_derivative_meas ρ X.property.meas
    (((Measure.measurable_coe X.property.meas).comp (field_meas ρ R)).ennreal_toReal)

theorem regular_iff (ρ : Measure (ℝ × ℝ)) (R s b : ℝ) :
    (s,-b) ∈ regular ρ R ↔ OrdinarySlice ρ s b (field ρ R (s,-b)) := by
  simp only [regular,mem_ofPred_eq,neg_neg]

theorem regular_or_infinite [IsFiniteMeasure ρ] (hr : 0 ≤ R) (hb : HorizontalBound ρ R)
    (s : ℝ) (X : Set ℝ) : ∀ᵐ p ∂column ρ X,
      (s,-intercept s p) ∈ regular ρ R ∨ InfiniteRate (projected ρ s X) (intercept s p) := by
  have ht : ∀ᵐ b ∂projected ρ s X,
      (s,-b) ∈ regular ρ R ∨ InfiniteRate (projected ρ s X) b := by
    let P := fun b => (s,-b) ∈ regular ρ R ∨ InfiniteRate (projected ρ s X) b
    change ∀ᵐ b ∂projected ρ s X, P b
    rw [(projected ρ s X).haveLebesgueDecomposition_add volume,ae_add_measure_iff]
    refine ⟨(infinite_rate_ae _).mono (fun _ h => Or.inr h),?_⟩
    filter_upwards [(withDensity_absolutelyContinuous volume _).ae_le (field_slice hr hb s)]
      with b h
    exact Or.inl ((regular_iff _ _ _ _).mpr h)
  exact ae_of_ae_map (intercept_measurable s).aemeasurable ht

end CutKernel

end Trace
end Directions
