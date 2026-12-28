module

public import Directions.Reduction.Trace27Attach

/-!
# Finite Borel measure uniqueness on products tested by rational windows
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

namespace CutKernel

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

theorem horizon_generate :
    (inferInstance : MeasurableSpace ℝ) = MeasurableSpace.generateFrom {X | Horizon X} := by
  apply le_antisymm
  · rw [show (inferInstance : MeasurableSpace ℝ) = borel ℝ from rfl,
      Real.borel_eq_generateFrom_Iic_rat]
    apply MeasurableSpace.generateFrom_mono
    intro X hx
    obtain ⟨q,hq⟩ := mem_iUnion.mp hx
    rw [mem_singleton_iff] at hq
    rw [hq]
    exact lower_mask q
  · exact MeasurableSpace.generateFrom_le fun _ h => Horizon.meas h

theorem horizon_ext {μ ν : Measure ℝ} [IsFiniteMeasure μ]
    (h : ∀ X : Set ℝ, Horizon X → μ X = ν X) : μ = ν := by
  have hp : IsPiSystem {X | Horizon X} :=
    fun _ hx _ hy _ => Horizon.inter hx hy
  exact Measure.ext_of_generateFrom_of_iUnion _ (fun _ => univ)
    horizon_generate hp (iUnion_const _) (fun _ => Or.inl rfl)
    (fun _ => measure_ne_top _ _) h

def readSnd (μ : Measure (α × β)) (U : Set α) :=
  (μ.restrict (Prod.fst ⁻¹' U)).map Prod.snd

instance finite_readSnd {μ : Measure (α × β)} [IsFiniteMeasure μ] (U : Set α) :
    IsFiniteMeasure (readSnd μ U) := by unfold readSnd; infer_instance

theorem readSnd_apply (μ : Measure (α × β)) (U : Set α)
    {V : Set β} (hv : MeasurableSet V) : readSnd μ U V = μ (U ×ˢ V) := by
  rw [readSnd,Measure.map_apply measurable_snd hv,
    Measure.restrict_apply (measurable_snd hv),inter_comm]
  rfl

theorem rect_ext {μ ν : Measure (α × ℝ)} [IsFiniteMeasure μ]
    (h : ∀ U : Set α, MeasurableSet U → ∀ V : Set ℝ, Horizon V → μ (U ×ˢ V) = ν (U ×ˢ V)) :
    μ = ν := by
  apply Measure.ext_prod
  intro U V hu hv
  have he : readSnd μ U = readSnd ν U := by
    apply horizon_ext
    intro X hx
    rw [readSnd_apply _ _ hx.meas,readSnd_apply _ _ hx.meas,h _ hu _ hx]
  rw [← readSnd_apply _ _ hv,← readSnd_apply _ _ hv,he]

end CutKernel

end Trace
end Directions
