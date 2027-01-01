/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Two.TwoView

/-!
# Uniform observation windows on a positive family of edges
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.TwoObserver

open Wiring Rank.Projection


variable {P X Y U V : Finset ℂ} {E F : Finset (ℂ × ℂ)} {e f g : ℂ × ℂ}
  {K D N A b c k L T H R M i j t q l m a s : ℕ} {r : ℤ} {x y u v p w : ℂ}

def View (P : Finset ℂ) (N q H A b : ℕ) (e : ℂ × ℂ) :=
  let i := tick P e.1 e.2
  ∃ r, (r = place P i e.1 ∨ r = place P i e.2) ∧
    Palette P i r N A b ∧ TwoObserver.Recorded P i r N q H

def Windows (P : Finset ℂ) (E : Finset (ℂ × ℂ)) (N q H A b : ℕ) : Prop :=
  ∀ e ∈ E, View P N q H A b e

theorem View.swap (h : View P N q H A b e) : View P N q H A b e.swap := by
  obtain ⟨r,hr,hp,hw⟩ := h
  simp only [View,Prod.fst_swap,Prod.snd_swap,tick_symm P e.2 e.1]
  exact ⟨r,hr.symm,hp,hw⟩

theorem Windows.restrict (h : Windows P E N q H A b)
    (hs : F ⊆ E ∨ F ⊆ E.image Prod.swap) : Windows P F N q H A b := by
  intro e he
  rcases hs with hs|hs
  · exact h _ (hs he)
  obtain ⟨f,hf,rfl⟩ := mem_image.mp (hs he)
  exact (h _ hf).swap

end Directions.BandGap.Lift.TwoObserver

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average
open Wild.Paths Projection.Raw
open Projection (point point_spec point_injective sites live sites_card mem_sites)
namespace Drawing

variable {B : ℝ}

open Wiring
open Projection (spot)


open Shelves
variable {P : ℕ → Finset ℂ} {h : Boards P B} {φ : ℕ → ℕ}
  {ν : ProbabilityMeasure (State B)} {x : State B} {S : ℕ → Sheet B} {w : ℕ → Tail.Window}
  {D L k C j : ℕ}

open TwoObserver
variable {W : ℕ → Finset Tail.Window} {z : ℤ} {q H N A b R : ℕ}

def ScreenBound (B : ℝ) (N q R H : ℕ) : Prop :=
  ∀ {x : State B}, (system B).Travelling x → (system B).Single x →
    (system B).Separated x → ¬(system B).Three x →
      q*((system B).glitches x N N R H).card < N^2

theorem exists_screens (B : ℝ) (q : ℕ) :
    ∃ R H : ℕ, ∀ᶠ N in atTop, ScreenBound B N q R H :=
  Flow.uniform_screen (P:=system B) q

theorem Pool.palettes (hw : Pool S z W) (N b : ℕ) :
    ∃ A, ∀ᶠ n in atTop, ∀ w ∈ W n,
      Palette (S n).points (column (S n).points w.1) w.2 N A b := by
  apply hw.uniform (A:=fun A s w => Palette s.points (column s.points w.1) w.2 N A b)
  intro x S w f hx hr _ hf
  filter_upwards [hr.atlas hx.typical hf N b] with n ha
  simpa only [col,add_zero] using ha.palette (S n).regular hx

theorem Pool.records (hw : Pool S z W) (hn : 0 < N) (hg : ScreenBound B N q R H) :
    ∀ᶠ n in atTop, ∀ w ∈ W n, TwoObserver.Recorded (S n).points (column (S n).points w.1) w.2 N q
      (3*(2*H+1)^2) := by
  apply hw.eventually (A:=fun s w => TwoObserver.Recorded s.points (column s.points w.1) w.2 N q (3*(2*H+1)^2))
  intro x S w hx hr ht
  filter_upwards [hr.atlas hx.typical tendsto_id N 0,
    hr.plot_eventually hx.typical.moves ht N] with n ha hp
  obtain ⟨D,G,hp⟩ := hp
  intro F hF
  apply hp.screened hx.typical.moves hx.typical.separates hn
    (hg hx.typical.moves hx.single hx.typical.separates hx.starts.1)
  intro e he
  apply ha.exchanges (S n).regular
  simpa only [col,add_zero] using hF e he

theorem Pool.origins (hw : Pool S z W) :
    ∀ᶠ n in atTop, ∀ w ∈ W n, tick (S n).points ((S n).pointAt w 0) ((S n).pointAt w z) =
      column (S n).points w.1 ∧
      place (S n).points (column (S n).points w.1) ((S n).pointAt w 0) = w.2 := by
  apply hw.eventually (A:=fun s w => tick s.points (s.pointAt w 0) (s.pointAt w z) =
    column s.points w.1 ∧ place s.points (column s.points w.1) (s.pointAt w 0) = w.2)
  intro x S w hx hr _
  filter_upwards [hr.cut_eq hx.starts.2,hr.flags (0,0)] with n hn hf
  refine ⟨by simpa only [cut,bead,col,add_zero] using hn,?_⟩
  exact (rank_value (S n).regular ((S n).member _ _ hf) (w n).1).symm.trans
    (((S n).rank_tag _ _).trans (zero_add _))

theorem Pool.windows (hw : Pool S z W) (hn : 0 < N) (hg : ScreenBound B N q R H) :
    ∃ A, ∀ b : ℕ, ∀ᶠ n in atTop,
      TwoObserver.Windows (S n).points (Drawing.crossings (S n) z (W n)) N q (3*(2*H+1)^2) A b := by
  obtain ⟨A,ha⟩ := hw.palettes N 0
  refine ⟨A,fun b => ?_⟩
  obtain ⟨_,hb⟩ := hw.palettes N b
  filter_upwards [ha,hb,hw.records hn hg,hw.origins] with n h₁ h₂ h₃ h₄ e he
  obtain ⟨w,hw,rfl⟩ := mem_image.mp he
  obtain ⟨hc,hv⟩ := h₄ w hw
  simp only [View,markEdge,hc]
  exact ⟨w.2,Or.inl hv.symm,⟨(h₂ w hw).same,(h₁ w hw).mixed,(h₁ w hw).order⟩,h₃ w hw⟩

end Drawing

end Directions.BandGap.Lift.Rank.Wild
