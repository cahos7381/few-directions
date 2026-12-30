/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.DuoGoal

/-!
# Reading a rank interval as an unbroken projection span
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average
open Wild.Paths Projection.Raw
open Projection (point point_spec point_injective sites live sites_card mem_sites)
namespace Drawing

variable {B : ℝ}

open Wiring
open Wiring.Sectors

theorem Sheet.rank_span (s : Sheet B) (w : Tail.Window) (N : ℕ)
    (hs : ∀ i ∈ Tail.axis N, flag (s.state w) (0,i) = true) :
    ∃ α, Set.InjOn (level α) ↑s.points ∧ Span s.points ((Tail.axis N).image (s.pointAt w)) α := by
  let t := column s.points w.1
  have hu (i) (hi : i ∈ Tail.axis N) : place s.points t (s.pointAt w i) = i+w.2 :=
    (rank_value s.regular (s.member _ _ (hs i hi)) w.1).symm.trans (s.rank_tag _ _)
  have hm : (Tail.axis N).image (s.pointAt w) ⊆ s.points := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact s.point_mem _ _ (hs i hi)
  obtain ⟨α,h⟩ := Ungar.sep.ordered s.regular.sep t
  have he (x) (hx : x ∈ s.points) (y) (hy : y ∈ s.points) (hl : level α x ≤ level α y) :
      place s.points t x ≤ place s.points t y :=
    le_of_not_gt fun hh => hl.not_gt ((h y hy x hx).mp ((SpanCount.order s.regular hy hx).mp hh))
  refine ⟨α,?_,hm,?_⟩
  · intro x hx y hy hh
    exact SpanCount.order_inj s.regular t hx hy
      ((he _ hx _ hy hh.le).antisymm (he _ hy _ hx hh.ge))
  intro x hx y hy z hz h₁ h₂
  have h₃ := he _ (hm hx) _ hz h₁
  have h₄ := he _ hz _ (hm hy) h₂
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  rw [hu i hi] at h₃
  rw [hu j hj] at h₄
  have hk : place s.points t z-w.2 ∈ Tail.axis N := by
    simp only [Tail.axis,mem_Icc] at hi hj ⊢
    omega
  refine mem_image.mpr ⟨_,hk,SpanCount.order_inj s.regular t (s.point_mem _ _ (hs _ hk)) hz ?_⟩
  rw [hu _ hk,sub_add_cancel]

theorem Reads.rank_span {x : State B} {S : ℕ → Sheet B} {w : ℕ → Tail.Window}
    (hr : Reads x S w) (N : ℕ) :
    ∀ᶠ n in atTop, ∃ α, Set.InjOn (level α) ↑(S n).points ∧
      Span (S n).points ((Tail.axis N).image (bead S w n)) α := by
  have he : ∀ᶠ n in atTop, ∀ i ∈ Tail.axis N, flag ((S n).state (w n)) (0,i) = true :=
    (eventually_all_finset _).mpr fun i _ => hr.flags (0,i)
  filter_upwards [he] with n hn
  exact (S n).rank_span (w n) N hn

end Drawing

end Directions.BandGap.Lift.Rank.Wild
