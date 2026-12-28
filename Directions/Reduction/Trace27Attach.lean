module

public import Directions.Reduction.Trace27Inactive

/-!
# Integrating a measurable family of finite laws over a scalar base
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

namespace CutKernel

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {κ : α → Measure β} {μ : Measure α} {F : α × β → ENNReal}

def attach (κ : α → Measure β) (a : α) := (κ a).map (Prod.mk a)

theorem attach_meas [∀ a, IsFiniteMeasure (κ a)] (hk : Measurable κ) :
    Measurable (attach κ) := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  have hu : Measurable (fun a => attach κ a univ) := by
    have he (a : α) : attach κ a univ = κ a univ := by
      rw [attach,Measure.map_apply (show Measurable (Prod.mk a : β → α × β)
        from measurable_const.prodMk measurable_id) MeasurableSet.univ,preimage_univ]
    simp_rw [he]
    exact (Measure.measurable_coe MeasurableSet.univ).comp hk
  induction s, hs using MeasurableSpace.induction_on_inter generateFrom_prod.symm isPiSystem_prod with
  | empty => simp
  | basic s hs =>
    obtain ⟨U,hU,V,hV,rfl⟩ := hs
    have he (a : α) : attach κ a (U ×ˢ V) = Measure.dirac a U * κ a V := by
      rw [← Measure.prod_prod,Measure.dirac_prod]
      rfl
    simp_rw [he]
    exact ((Measure.measurable_coe hU).comp Measure.measurable_dirac).mul
      ((Measure.measurable_coe hV).comp hk)
  | compl s hs ih =>
    have ha (a : α) : IsFiniteMeasure (attach κ a) := by unfold attach; infer_instance
    simp_rw [measure_compl hs (measure_ne_top _ _)]
    exact hu.sub ih
  | iUnion s hd hm ih =>
    simp_rw [measure_iUnion hd hm]
    exact Measurable.tsum ih

theorem variable_integral_meas [∀ a, IsFiniteMeasure (κ a)] (hk : Measurable κ)
    (hf : Measurable F) : Measurable (fun a => ∫⁻ y,F (a,y) ∂κ a) := by
  have he (a : α) : (∫⁻ y,F (a,y) ∂κ a) = ∫⁻ z,F z ∂attach κ a :=
    (lintegral_map hf (measurable_const.prodMk measurable_id)).symm
  simp_rw [he]
  exact (Measure.measurable_lintegral hf).comp (attach_meas hk)

def joinLaw (μ : Measure α) (κ : α → Measure β) := μ.bind (attach κ)

theorem joinLaw_integral [∀ a, IsFiniteMeasure (κ a)] (hk : Measurable κ)
    (hf : Measurable F) : (∫⁻ z,F z ∂joinLaw μ κ) = ∫⁻ a,∫⁻ y,F (a,y) ∂κ a ∂μ := by
  rw [joinLaw,Measure.lintegral_bind (attach_meas hk).aemeasurable hf.aemeasurable]
  apply lintegral_congr
  intro a
  exact lintegral_map hf (measurable_const.prodMk measurable_id)

theorem joinLaw_rect [∀ a, IsFiniteMeasure (κ a)] (hk : Measurable κ)
    {U : Set α} {V : Set β} (hu : MeasurableSet U) (hv : MeasurableSet V) :
    joinLaw μ κ (U ×ˢ V) = ∫⁻ a in U,κ a V ∂μ := by
  rw [joinLaw,Measure.bind_apply (hu.prod hv) (attach_meas hk).aemeasurable,
    ← lintegral_indicator hu]
  apply lintegral_congr
  intro a
  rw [attach,← Measure.dirac_prod,Measure.prod_prod,Measure.dirac_apply' _ hu]
  by_cases ha : a ∈ U
  · rw [indicator_of_mem ha,indicator_of_mem ha,Pi.one_apply,one_mul]
  · rw [indicator_of_notMem ha,indicator_of_notMem ha,zero_mul]

theorem restrict_meas (hk : Measurable κ) {V : Set β}
    (hv : MeasurableSet V) : Measurable (fun a => (κ a).restrict V) := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  simp_rw [Measure.restrict_apply hs]
  exact (Measure.measurable_coe (hs.inter hv)).comp hk

end CutKernel

end Trace
end Directions
