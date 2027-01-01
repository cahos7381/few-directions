/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Limit.StepDrawn
public import Frontier.Windows.PacketWeak
public import Lift30.Ranks.RecoverMarks

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average

namespace Drawing
variable {B : ℝ} {x : State B} {μ : Measure (State B)}

variable {S : ℕ → Sheet B} {w : ℕ → Tail.Window}

theorem Reads.encode_plots (h : Reads x S w) (hu : (system B).UniquePartners x)
    (hd : (system B).Travelling x) (hi : Injective ((system B).speed x)) :
    (Rank.Drawing.system B).FinitePlots (encode x) 2 := by
  intro n
  obtain ⟨m,D,G,hp⟩ := (h.bare hd n).exists
  refine ⟨_,D,hp.injective,LineBound.of_general ?_,?_⟩
  · intro a ha b hb c hc hab hac hbc ht
    obtain ⟨i,hi',rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hc
    have h₁ := ne_of_apply_ne _ hab
    have h₂ := ne_of_apply_ne _ hac
    have h₃ := ne_of_apply_ne _ hbc
    obtain ⟨t,ht₁,ht₂⟩ :=
      hp.trace hi' hj hk h₁ h₂ (hp.visible hi' hj (hi.ne h₁)) ((collinear_iff_code hab hac).mp ht)
    exact h₃ (hu ht₁ ht₂)
  intro t i k _ hi hk hs
  exact hp.reads hi hk ((encode_swap (h.unit_steps hu) _ _ _).mp hs)

theorem encode_rows [IsFiniteMeasure μ] [NeZero μ] (h : (system B).Stationary μ)
    (ht : Integrable (system B).stepSize μ) (hr : ∀ᵐ x ∂μ, Readable x)
    (hu : ∀ᵐ x ∂μ, (system B).UniquePartners x)
    (hi : ∀ᵐ x ∂μ, Injective ((system B).speed x)) :
    ∃ F, Rank.Drawing.LimitRows (μ.map encode) F := by
  have hv : ∀ᵐ x ∂μ, Paths.Valid x.1 := hr.mono fun _ ⟨_,_,hh⟩ => hh.validGraph
  have hs : ∀ᵐ x ∂μ, (system B).UnitSteps x := by
    filter_upwards [hr,hu] with x hr hu
    obtain ⟨_,_,hh⟩ := hr
    exact hh.unit_steps hu
  have hm := encode_stationary h
  have hj := encode_injective h ht hv hs hi
  have hl : ∀ᵐ y ∂μ.map encode, (Rank.Drawing.system B).Single y := by
    apply encode_ae h hv hs
    filter_upwards [hr,hs] with x hr hs
    obtain ⟨_,_,hh⟩ := hr
    exact encode_single hs hh.single
  have hp : ∀ᵐ y ∂μ.map encode, Rank.Drawing.Paired y := by
    apply encode_ae h hv hs
    filter_upwards [hr,hs,hu] with x hr hs hu
    obtain ⟨_,_,hh⟩ := hr
    exact encode_paired hs (hh.paired hu)
  have hg : ∀ᵐ y ∂μ.map encode, (Rank.Drawing.system B).FinitePlots y 2 := by
    apply encode_ae h hv hs
    filter_upwards [hr,h.drifts ht,hi,hu] with x hr hd hi hu
    obtain ⟨_,_,hh⟩ := hr
    exact hh.encode_plots hu hd hi
  have : NeZero (μ.map encode) :=
    ⟨(Measure.map_ne_zero_iff (encode_measurable h).aemeasurable).mpr (NeZero.ne μ)⟩
  obtain ⟨X,hX,hx⟩ := (encode_marked h hr hs).recover hm hl hj
  obtain ⟨F,hF,he,hq⟩ := hX.rows hm hl hj hx
  refine ⟨F,hm,hl,hp,⟨2,hg⟩,⟨hF.source,hF.ready,?_,hF.shifts⟩,he,hq⟩
  exact hF.agrees.mono fun _ hw => ⟨hw.1,rfl,hw.2.2⟩

variable {P : ℕ → Finset ℂ} {h : Boards P B} {φ : ℕ → ℕ} {ν : ProbabilityMeasure (State B)}

theorem Weak.readable (e : Weak h φ ν) :
    ∀ᵐ x ∂(ν : Measure (State B)), Readable x := by
  have ha : Large P (fun _ _ _ => True) := by
    intro L q
    filter_upwards with n
    simp
  filter_upwards [e.select ha] with x hh
  obtain ⟨p,w,hr,_⟩ := hh
  exact ⟨_,w,hr⟩

end Drawing
end Directions.BandGap.Lift.Rank.Wild
