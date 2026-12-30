/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.WildRead

/-!
# Finite readback at a total limit
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average Wild.Paths
namespace Drawing

open Projection.Raw
open Projection (point point_spec point_injective sites live sites_card mem_sites)
variable {B : ℝ}

def samples (B : ℝ) : Set (State B) :=
  {x | ∃ (S : Sheet B) (w : Tail.Window), w ∈ box S.points ∧ S.state w = x}

def Deep (x : State B) : Prop := ∀ w, flag x w = true

structure Reads (x : State B) (S : ℕ → Sheet B) (w : ℕ → Tail.Window) : Prop where
  deep : Deep x
  validGraph : Valid x.1
  conv : Tendsto (fun n => (S n).state (w n)) atTop (𝓝 x)

variable {x : State B} {S : ℕ → Sheet B} {w : ℕ → Tail.Window}

theorem eventually_read {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    {f : State B → A} (hf : Continuous f) {u : ℕ → State B}
    (ht : Tendsto u atTop (𝓝 x)) : ∀ᶠ n in atTop, f (u n) = f x := by
  have he := (hf.tendsto x).comp ht
  rw [nhds_discrete, tendsto_pure] at he
  exact he

namespace Reads

theorem flags (h : Reads x S w) (v : Tail.Window) :
    ∀ᶠ n in atTop, flag ((S n).state (w n)) v = true := by
  simpa only [h.deep v] using eventually_read (continuous_flag v) h.conv

theorem ranks (h : Reads x S w) (j i : ℤ) :
    ∀ᶠ n in atTop, (system B).rank ((S n).state (w n)) j i = (system B).rank x j i :=
  read_rank h.conv h.validGraph (fun n => (S n).valid_state _) j i

theorem swap (h : Reads x S w) {j i k : ℤ} (hs : (system B).Swap x j i k) :
    ∀ᶠ n in atTop, (system B).Swap ((S n).state (w n)) j i k := by
  filter_upwards [h.ranks j i,h.ranks j k,h.ranks (j+1) i,h.ranks (j+1) k] with n hi hk hi' hk'
  unfold Flow.Swap Flip at *
  rwa [hi,hk,hi',hk']

theorem single (h : Reads x S w) : (system B).Single x := by
  intro i k j l hj hl
  obtain ⟨n,hn,hn'⟩ := ((h.swap hj).and (h.swap hl)).exists
  exact (S n).single (w n) hn hn'

end Reads

end Drawing

end Directions.BandGap.Lift.Rank.Wild
