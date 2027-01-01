/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Injective.WildShift

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average

namespace Drawing
variable {B : ℝ} {x : State B} {μ : Measure (State B)}

variable {z u : ℤ → ℝ} {i k j : ℤ}

def velocity (x : State B) (i : ℤ) := -(system B).speed x i
def time (x : State B) := Rank.clock (clockData x)
def position (x : State B) (i : ℤ) :=
  (velocity x i-velocity x 0)*time x ((system B).timeOf x i 0)

theorem velocity_measurable (h : (system B).Stationary μ) (i : ℤ) :
    Measurable (fun x : State B => velocity x i) :=
  (h.measurable_speed i).neg

theorem time_measurable (j : ℤ) :
    Measurable (fun x : State B => time x j) :=
  measurable_ratios.clock j

theorem position_measurable (h : (system B).Stationary μ) (i : ℤ) :
    Measurable (fun x : State B => position x i) :=
  ((velocity_measurable h i).sub (velocity_measurable h 0)).mul
    (measurable_watch (Y:=time) (h.measurable_timeOf i 0) time_measurable)

theorem space_law (h : (system B).Stationary μ) (hi : ∀ᵐ x ∂μ, Intact x) :
    SpaceLaw μ Y watch := by
  refine ⟨Y_measurable h,measurable_ratios.dial,?_⟩
  intro k
  refine ⟨_,h.space k,?_⟩
  filter_upwards [hi,(h.space k).quasiMeasurePreserving.ae hi] with x hx hx'
  exact ⟨hx.watch_space k,(hx.shift hx').2⟩

theorem mark_law [NeZero μ] (h : (system B).Stationary μ) (hi : ∀ᵐ x ∂μ, Intact x) :
    ∃ D, Rank.MarkLaw μ D X ∧ ∀ᵐ x ∂μ, ∃ h : Intact x, D x = h.diagram := by
  obtain ⟨N,hN,hm,hz⟩ := exists_measurable_superset_of_null (ae_iff.mp hi)
  have he : ∀ᵐ x ∂μ, x ∉ N := ae_iff.mpr (by simpa only [not_not,Set.ofPred_mem_eq])
  have hi' (x : State B) (hh : x ∉ N) : Intact x := by
    by_contra hn
    exact hh (hN hn)
  obtain ⟨x₀,h₀⟩ := hi.exists
  let D : State B → Diagram := fun x => if hh : x ∈ N then h₀.diagram else (hi' x hh).diagram
  refine ⟨D,⟨X_measurable h,?_,?_⟩,?_⟩
  · intro j i
    have hr : (fun x => (D x).rank j i) =
        (fun x => if x ∈ N then (system B).rank x₀ j i else (system B).rank x j i) := by
      ext x
      by_cases hx : x ∈ N
      · simp only [D,dite_eq_left hx,ite_eq_left hx]; rfl
      simp only [D,dite_eq_right hx,ite_eq_right hx]; rfl
    exact (show Measurable (fun n : ℤ => (n:ℝ)) from .of_discrete).comp
      (show Measurable (fun x => (D x).rank j i) by
        rw [hr]
        exact Measurable.ite hm measurable_const (h.ranks _ _))
  · intro k
    refine ⟨_,h.space k,?_⟩
    filter_upwards [he,(h.space k).quasiMeasurePreserving.ae he] with x hx hx' i
    refine ⟨((hi' x hx).shift (hi' _ hx')).1 i |>.symm,?_⟩
    intro j
    simp only [D,dite_eq_right hx,dite_eq_right hx',Intact.diagram,(system B).spatial]
    rw [add_comm i k]
    omega
  filter_upwards [he] with x hx
  exact ⟨hi' x hx,dite_eq_right hx⟩

structure Normal (x : State B) : Prop extends Intact x where
  growth : ∃ a, Calibrated (X x) (Y x) (watch x) ((system B).speed x) a
    (clockSpeed (clockData x))

theorem calibrated [IsFiniteMeasure μ] (h : (system B).Stationary μ)
    (hi : ∀ᵐ x ∂μ, Intact x) :
    ∀ᵐ x ∂μ, Normal x := by
  by_cases hn : μ = 0
  · simp [hn]
  let : NeZero μ := ⟨hn⟩
  obtain ⟨D,hd,he⟩ := mark_law h hi
  filter_upwards [(space_law h hi).calibrated hd,he] with x hc hx
  obtain ⟨hx,hh⟩ := hx
  rw [hh] at hc
  obtain ⟨a,b,hb⟩ := hc _ hx.physical
  refine ⟨hx,a,?_⟩
  rw [clockSpeed_of_slope hb.rate]
  exact hb

variable {P : ℕ → Finset ℂ} {h : Boards P B} {φ : ℕ → ℕ} {ν : ProbabilityMeasure (State B)}

theorem Weak.intact (e : Weak h φ ν) :
    ∀ᵐ x ∂((ν : Measure (State B)).restrict (system B).lone), Intact x := by
  filter_upwards [ae_restrict_of_ae e.readable,ae_restrict_of_ae e.regular,
    ae_restrict_mem e.stationary.measurable_lone] with x hr hg hi
  change Injective ((system B).speed x) at hi
  have h₃ : (system B).Three x :=
    ⟨0,1,2,hi.ne (by decide),hi.ne (by decide),hi.ne (by decide)⟩
  obtain ⟨_,_,hh⟩ := hr
  obtain ⟨a,b,_,hab,_⟩ := h₃.sorted
  obtain ⟨u,hu,_⟩ := hh.recover hg h₃ hab
  exact ⟨⟨_,_,hh⟩,hi,_,u,hu⟩

theorem Weak.normal (e : Weak h φ ν) :
    ∀ᵐ x ∂((ν : Measure (State B)).restrict (system B).lone), Normal x :=
  calibrated e.stationary.lone e.intact

end Drawing
end Directions.BandGap.Lift.Rank.Wild
