/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Limit.StepEncode

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average

namespace Drawing
variable {B : ℝ} {x : State B} {μ : Measure (State B)}

def decode (y : Rank.Drawing.State B) : State B :=
  (fun w j k => decide (Rank.Paths.disp y.1.val w j = k),y.2)

theorem decode_measurable : Measurable (decode (B:=B)) := by
  refine Measurable.prodMk ?_ measurable_snd
  refine Measurable.of_eval fun w => Measurable.of_eval fun j => Measurable.of_eval fun k => ?_
  exact (measurable_of_countable (f:=fun i : ℤ => decide (i=k))).comp
    (((Rank.Paths.continuous_disp w j).comp (continuous_subtypeVal.comp continuous_fst)).measurable)

theorem decode_encode (hr : Paths.Valid x.1) (hu : (system B).UnitSteps x) :
    decode (encode x) = x := by
  refine Prod.ext ?_ (encode_marks x)
  funext w j k
  have he : Rank.Paths.disp (encode x).1.val w j = Paths.disp x.1 w j := by
    change (system B).bounded.rank ((system B).root x w.1 w.2) j 0 = _
    rw [(hu.root w.1 w.2).rank,Paths.root_eq]
    change 0 + Paths.disp (Paths.translate w x.1) (0,0) j = _
    rw [Paths.disp_translate,show ((0,0) : Tail.Window) = 0 from rfl,add_zero,zero_add]
  apply Bool.eq_iff_iff.mpr
  change decide (Rank.Paths.disp (encode x).1.val w j = k) = true ↔ Paths.hit x.1 w j k
  rw [decide_eq_true_iff,he]
  exact Paths.disp_iff hr _ _ _

theorem encode_ae (h : (system B).Stationary μ)
    (hr : ∀ᵐ x ∂μ, Paths.Valid x.1) (hu : ∀ᵐ x ∂μ, (system B).UnitSteps x)
    {Q : Rank.Drawing.State B → Prop} (hQ : ∀ᵐ x ∂μ, Q (encode x)) :
    ∀ᵐ y ∂μ.map encode, Q y := by
  have hf := encode_measurable h
  have hd := decode_measurable (B:=B)
  have hg : ∀ᵐ x ∂μ, decode (encode x) = x :=
    (hr.and hu).mono fun _ h => decode_encode h.1 h.2
  have he : ∀ᵐ y ∂μ.map encode, encode (decode y) = y := by
    apply (ae_map_iff hf.aemeasurable (measurableSet_eq_fun (hf.comp hd) measurable_id)).mpr
    exact hg.mono fun _ ha => congrArg encode ha
  have hm : MeasurePreserving decode (μ.map encode) μ := by
    refine ⟨hd, ?_⟩
    rw [Measure.map_map hd hf,Measure.map_congr (show decode ∘ encode =ᵐ[μ] id from hg),
      Measure.map_id]
  filter_upwards [he,hm.quasiMeasurePreserving.ae hQ] with y hy hz
  rwa [←hy]

theorem encode_injective [IsFiniteMeasure μ] (h : (system B).Stationary μ)
    (ht : Integrable (system B).stepSize μ)
    (hr : ∀ᵐ x ∂μ, Paths.Valid x.1) (hu : ∀ᵐ x ∂μ, (system B).UnitSteps x)
    (hi : ∀ᵐ x ∂μ, Injective ((system B).speed x)) :
    ∀ᵐ y ∂μ.map encode, Injective ((Rank.Drawing.system B).speed y) := by
  have hp : MeasurePreserving encode μ (μ.map encode) := ⟨encode_measurable h,rfl⟩
  apply encode_ae h hr hu
  filter_upwards [hu,hi,h.drifts ht,hp.quasiMeasurePreserving.ae (encode_stationary h).drifts]
    with x hx hv h₁ h₂
  have he : (Rank.Drawing.system B).speed (encode x) = (system B).speed x := by
    funext i
    have hh := h₂ i
    rw [encode_rank hx] at hh
    exact tendsto_nhds_unique hh (h₁ i)
  rwa [he]

end Drawing
end Directions.BandGap.Lift.Rank.Wild
