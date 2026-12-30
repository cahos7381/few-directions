/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Local.LocalPoleShift
public import Lift30.Local.LocalPoleMeasurable
/-!
# A moving point at infinity gives a stationary affine clock
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory Function
open scoped Classical

namespace Directions.BandGap.Lift

open Rank Projective
attribute [local instance] pointMetric pointMeasurable pointBorel

namespace Pole

variable {Ω K E : Type} [MeasurableSpace Ω] [Field K] [Countable K] [NormedField E]
    [MeasurableSpace E] [ProperSpace E] [BorelSpace E]
    {φ : K →+* E} {ξ : Ω → OnePoint E} {μ : Measure Ω}
    {F : Flow Ω} {P : Ω → Profile} {Q D : Ω → ℤ → K × K}
    {g : Ω → Projective.Matrix K}

omit [Countable K] [MeasurableSpace E] [ProperSpace E] [BorelSpace E] in
theorem transport (h : LocalRowLaw F μ P) (hc : LocalCoordinates F μ Q D g)
    (hr : ∀ᵐ ω ∂μ, Regular φ (ξ ω) (D ω))
    (ht : ∀ᵐ ω ∂μ, ξ (F.time.pos ω) = action φ (g ω) (ξ ω)) (t : ℤ) :
    ∀ᵐ ω ∂μ,
      Step F.time F.rank (fun y => V φ (ξ y) (Q y)) ω t ∧
      Step F.time (fun _ k i => i-k) (fun y => S φ (ξ y) (D y)) ω t := by
  apply time_steps h.stationary _ t
  filter_upwards [hr,ht,hc.temporal] with ω hw hz he
  exact time hw hz he.1 he.2

theorem data (h : LocalRowLaw F μ P) (hc : LocalCoordinates F μ Q D g) (hm : Measurable ξ)
    (hs : ∀ k, ∀ᵐ ω ∂μ, ξ (F.space.move k ω) = ξ ω)
    (ht : ∀ᵐ ω ∂μ, ξ (F.time.pos ω) = action φ (g ω) (ξ ω))
    (he : ∀ᵐ ω ∂μ, ∀ j, ray φ (D ω j) ≠ ξ ω) :
    LocalChartData F μ P Q D φ (fun ω => V φ (ξ ω) (Q ω))
      (fun ω => Y φ (ξ ω) (Q ω) (D ω)) (fun ω => S φ (ξ ω) (D ω)) := by
  have hr : ∀ᵐ ω ∂μ, Regular φ (ξ ω) (D ω) :=
    (hc.nonzero.and he).mono fun _ hw => regular hw.1 hw.2
  obtain ⟨X,R,hX⟩ := h.represents
  have hp : ∀ᵐ ω ∂μ, ∀ i l, i ≠ l →
      Ray (Q ω i - Q ω l) (D ω ((P ω).grid.hit i l)) := by
    filter_upwards [hc.reads,hX.contact] with ω hw hj i l hne
    exact hw _ _ _ ((hj _ _ _).mpr ⟨hne,rfl⟩)
  refine ⟨⟨fun i => measurable_flat φ hm (hc.q_sets i),?_,?_⟩,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · filter_upwards [hr,hp] with ω hw hj
    exact fun i l hq => by_contra fun hne => hw.distinct (hj i l hne) hq
  · intro t k
    have hk := (hc.spatial k).and (hs k)
    filter_upwards [transport h hc hr ht t,(h.stationary.time t).quasiMeasurePreserving.ae hk]
      with ω hw hq
    obtain ⟨a,b,ha,ha'⟩ := hw.1
    obtain ⟨c,d,hc,hc'⟩ := space φ (ξ (F.time.move t ω)) hq.1.2.2
    refine ⟨c*a,c*b+d,mul_ne_zero hc ha,fun i => ?_⟩
    dsimp only at ha'
    rw [Flow.relabel_apply,Flow.root,hq.2,hc',ha']
    ring
  · exact fun i => (measurable_vertical φ hm (hc.q_sets i)).sub
      ((measurable_flat φ hm (hc.q_sets i)).mul (measurable_grad φ hm (hc.d_sets 0)))
  · exact fun j => (measurable_grad φ hm (hc.d_sets j)).sub (measurable_grad φ hm (hc.d_sets 0))
  · exact hr.mono fun _ hw => hw.projective
  · filter_upwards [hr,hp] with ω hw hj i l hne
    exact hw.linked (hj i l hne)
  · exact Eventually.of_forall fun _ => sub_self _
  · intro k
    filter_upwards [hc.spatial k,hs k] with ω hw hz
    rw [hz,funext hw.1]
  · intro t
    filter_upwards [transport h hc hr ht t] with ω hw
    exact recentered (F:=F) hw.2 (sub_self _)
  exact Eventually.of_forall fun _ => affine ..

end Pole

theorem localCharts : LocalCharts := by
  intro K E _ _ _ _ _ _ φ
  refine ⟨Pole.ray φ,Pole.action φ,Pole.local_action φ,?_⟩
  intro Ω _ F μ _ P Q D g ξ h hc hm hs ht he
  exact ⟨_,_,_,Pole.data h hc hm hs ht he⟩

end Directions.BandGap.Lift
