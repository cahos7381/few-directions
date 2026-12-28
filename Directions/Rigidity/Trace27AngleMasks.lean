module

public import Directions.Rigidity.Trace27EdgeDensity

/-!
# A countable determining family of complex rectangles
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

namespace LayerBridge

open Filter Directions.Trace.Chord CutKernel SampleScreen Mantle
open scoped Topology Classical

variable {μ : Measure ℂ} [IsFiniteMeasure μ] {σ : Measure ℝ} {S T : Set ℂ}
    {G : Set ℝ} {o : ℂ} {s t x H : ℝ}

def planeMask (X Y : Set ℝ) := Complex.measurableEquivRealProd ⁻¹' (X ×ˢ Y)

def planeMasks := Set.image2 planeMask {X | Horizon X} {Y | Horizon Y}

theorem masks_countable : planeMasks.Countable :=
  horizon_countable.image2 horizon_countable _

theorem mask_meas (h : S ∈ planeMasks) : MeasurableSet S := by
  obtain ⟨X,hx,Y,hy,rfl⟩ := h
  exact Complex.measurableEquivRealProd.measurable ((Horizon.meas hx).prod (Horizon.meas hy))

theorem mask_all : univ ∈ planeMasks := by
  refine ⟨univ,Or.inl rfl,univ,Or.inl rfl,?_⟩
  simp [planeMask]

def readFst (η : Measure (ℝ × ℝ)) (Y : Set ℝ) :=
  (η.restrict (Prod.snd ⁻¹' Y)).map Prod.fst

theorem readFst_apply (η : Measure (ℝ × ℝ)) (Y : Set ℝ) {X : Set ℝ}
    (hx : MeasurableSet X) : readFst η Y X = η (X ×ˢ Y) := by
  rw [readFst,Measure.map_apply measurable_fst hx,Measure.restrict_apply (measurable_fst hx)]
  rfl

theorem masks_ext {ν : Measure ℂ} (h : ∀ S ∈ planeMasks, μ S = ν S) : μ = ν := by
  let e := Complex.measurableEquivRealProd
  apply e.measurableEmbedding.map_injective
  apply rect_ext
  intro X hx Y hy
  rw [← readFst_apply _ Y hx,← readFst_apply _ Y hx]
  have : IsFiniteMeasure (readFst (μ.map e) Y) := by unfold readFst; infer_instance
  suffices readFst (μ.map e) Y = readFst (ν.map e) Y from by rw [this]
  apply horizon_ext
  intro U hu
  rw [readFst_apply _ _ hu.meas,readFst_apply _ _ hu.meas,
    Measure.map_apply e.measurable (hu.meas.prod hy.meas),
    Measure.map_apply e.measurable (hu.meas.prod hy.meas)]
  exact h _ ⟨U,hu,Y,hy,rfl⟩

def Marked (μ : Measure ℂ) (C : ℝ) (R : (ℂ → ℝ) → ℂ → ℝ)
    (η : Measure (ℂ × ℂ)) : Prop :=
  ∀ S ∈ planeMasks,∀ T ∈ planeMasks, η.real (S ×ˢ T) = rowPair μ C R (mark S) (mark T)

theorem marked_ae [IsFiniteMeasure σ] (hr : 0 ≤ H) (hp : HorizontalBound (centered μ o) H)
    (ho : ObservationBound (centered μ o) σ) :
    ∀ᵐ s,∀ {C 𝒜 R},AngularData μ s C 𝒜 R → Marked μ C R (edgeAt μ o H s) := by
  have h : ∀ᵐ s,∀ S ∈ planeMasks,∀ T ∈ planeMasks,∀ {C 𝒜 R},AngularData μ s C 𝒜 R →
      (edgeAt μ o H s).real (S ×ˢ T) = rowPair μ C R (mark S) (mark T) :=
    (ae_ball_iff masks_countable).mpr fun _ hS =>
      (ae_ball_iff masks_countable).mpr fun _ hT =>
        edgeAt_rect hr hp ho (mask_meas hS) (mask_meas hT)
  exact h.mono fun _ he _ _ _ hd S hS T hT => he S hS T hT hd

end LayerBridge

end Trace
end Directions
