/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Injective.WalkBase

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average

namespace Drawing
variable {B : ℝ} {x : State B} {μ : Measure (State B)}

variable {z u : ℤ → ℝ} {i k j : ℤ}

open _root_.Lift30
namespace Walking

variable {L M : ℝ}

structure Nice (L : ℝ) (x : State B) : Prop extends Normal x where
  valid : Paths.Valid x.1
  read : Rich.Physical ((system B).timeOf x)
  classes : Rich.FiniteClasses (Rich.common ((system B).timeOf x))
  quiet : Quiet L x
  centered : ∀ t i, center L ((system B).root x t i) = center L x

theorem nice [IsFiniteMeasure μ] (h : (system B).Stationary μ)
    (hi : ∀ᵐ x ∂μ, Intact x) (hp : Rich.PhysicalLaw μ (system B).timeOf) (L : ℝ) :
    ∀ᵐ x ∂μ, Nice L x := by
  filter_upwards [calibrated h hi,hp.read,hp.finite,quiet h L,centered h L]
    with x hx hr hf hq hc
  obtain ⟨_,_,ht⟩ := hx.reads
  exact ⟨hx,ht.validGraph,hr,hf,hq,hc⟩

abbrev Saved (B : ℝ) := State B × Base

def save (L : ℝ) (x : State B) : Saved B := (x,notice L x)
def Saved.ok (L : ℝ) (y : Saved B) := Nice L y.1 ∧ y.2 = notice L y.1

theorem save_measurable (h : (system B).Stationary μ) (L : ℝ) :
    Measurable (save (B:=B) L) := measurable_id.prodMk (notice_measurable h L)

theorem save_ok (h : (system B).Stationary μ) (hn : ∀ᵐ x ∂μ, Nice L x) :
    ∀ᵐ y ∂μ.map (save L), Saved.ok L y := by
  have hm := save_measurable h L
  have hp : (μ.map (save L)).map Prod.fst = μ := by
    rw [Measure.map_map measurable_fst hm]
    exact Measure.map_id
  have h₁ : ∀ᵐ y ∂μ.map (save L), Nice L y.1 :=
    ae_of_ae_map measurable_fst.aemeasurable (by rw [hp]; exact hn)
  have h₂ : ∀ᵐ y ∂μ.map (save L), y.2 = notice L y.1 := by
    apply (ae_map_iff hm.aemeasurable
      (measurableSet_eq_fun measurable_snd ((notice_measurable h L).comp measurable_fst))).mpr
    exact Eventually.of_forall (fun _ => rfl)
  exact h₁.and h₂

instance saved_metric (B : ℝ) : MetricSpace (Saved B) :=
  TopologicalSpace.metrizableSpaceMetric (Saved B)

instance saved_nonempty (B : ℝ) : Nonempty (Saved B) :=
  ⟨(fun _ _ _ => false,fun _ =>
    (false,⟨0,neg_nonpos.mpr (abs_nonneg B),abs_nonneg B⟩,
      fun _ => ⟨0,le_rfl,zero_le_one⟩)),false,false,Second.clip 2 0⟩

def law (L : ℝ) (x : State B) :=
  squareLaw (system B).time (system B).space (save L) x

structure Start (L : ℝ) (x : State B) : Prop extends Nice L x where
  tends : Tendsto (squareSample (system B).time (system B).space (save L) x) atTop
    (𝓝 (law L x))
  ok : ∀ᵐ y ∂(law L x:Measure (Saved B)), Saved.ok L y

theorem starts [IsFiniteMeasure μ] (h : (system B).Stationary μ)
    (hi : ∀ᵐ x ∂μ, Intact x) (hp : Rich.PhysicalLaw μ (system B).timeOf) (L : ℝ) :
    ∀ᵐ x ∂μ, Start L x := by
  have hn := nice h hi hp L
  have hm := save_measurable h L
  filter_upwards [hn,squareSample_limit h.time h.space hm,
    square_ae h.time h.space hm (save_ok h hn)] with x hx ht he
  exact ⟨hx,ht,he⟩

end Walking
end Drawing
end Directions.BandGap.Lift.Rank.Wild
