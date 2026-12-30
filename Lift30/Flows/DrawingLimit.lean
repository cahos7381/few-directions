/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.DrawingRead

/-!
# Recovering every finite pattern and the original clock from a limit
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank

open MeasureTheory Topology Function Average Paths
namespace Drawing

open Projection
variable {B : ℝ}

def samples (B : ℝ) : Set (State B) :=
  {x | ∃ (S : Sheet B) (w : Tail.Window), w ∈ box S.points ∧ S.state w = x}

def Deep (x : State B) : Prop := ∀ w, flag x w = true

structure Reads (x : State B) (S : ℕ → Sheet B) (w : ℕ → Tail.Window) : Prop where
  deep : Deep x
  conv : Tendsto (fun n => (S n).state (w n)) atTop (𝓝 x)

variable {x : State B} {S : ℕ → Sheet B} {w : ℕ → Tail.Window}

theorem reading (hc : x ∈ closure (samples B)) (hd : Deep x) : ∃ S w, Reads x S w := by
  obtain ⟨u,hu,ht⟩ := mem_closure_iff_seq_limit.mp hc
  change ∀ n, ∃ (S : Sheet B) (w : Tail.Window), w ∈ box S.points ∧ S.state w = u n at hu
  choose S w _ he using hu
  exact ⟨S,w,hd,ht.congr' (Eventually.of_forall fun n => (he n).symm)⟩

theorem flag_initial (hc : x ∈ closure (samples B)) : flag x 0 = true := by
  have hs : samples B ⊆ {y | flag y 0 = true} := by
    rintro _ ⟨D,v,hv,rfl⟩
    exact (D.flag_iff v 0).mpr (by simpa)
  exact (closure_minimal hs (isClosed_eq (continuous_flag 0) continuous_const)) hc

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
  eventually_read (continuous_rank _ _) h.conv

theorem swap (h : Reads x S w) {j i k : ℤ} (hs : (system B).Swap x j i k) :
    ∀ᶠ n in atTop, (system B).Swap ((S n).state (w n)) j i k := by
  filter_upwards [h.ranks j i,h.ranks j k,h.ranks (j+1) i,h.ranks (j+1) k] with n hi hk hi' hk'
  unfold Flow.Swap Flip at *
  rwa [hi,hk,hi',hk']

theorem single (h : Reads x S w) : (system B).Single x := by
  intro i k j l hj hl
  obtain ⟨n,hn,hn'⟩ := ((h.swap hj).and (h.swap hl)).exists
  exact (S n).single (w n) hn hn'

theorem plots (h : Reads x S w) : (system B).FinitePlots x ⌊B⌋₊ := by
  intro N
  let A := Tail.axis N
  have hf : ∀ᶠ n in atTop, ∀ i ∈ A, flag ((S n).state (w n)) (0,i) = true :=
    (eventually_all_finset A).mpr fun i _ => h.flags _
  have hs : ∀ᶠ n in atTop, ∀ j ∈ A, ∀ i ∈ A, ∀ k ∈ A,
      (system B).Swap x j i k → (system B).Swap ((S n).state (w n)) j i k := by
    refine (eventually_all_finset A).mpr fun j _ => (eventually_all_finset A).mpr fun i _ =>
      (eventually_all_finset A).mpr fun k _ => ?_
    by_cases he : (system B).Swap x j i k
    · exact (h.swap he).mono fun _ hh _ => hh
    exact Eventually.of_forall fun _ hh => (he hh).elim
  obtain ⟨n,hn,hh⟩ := (hf.and hs).exists
  refine ⟨(S n).pointAt (w n), fun j => wrap ((S n).atTime (w n) j), ?_, ?_, ?_⟩
  · intro i hi k hk he
    exact ((S n).board.tag_bij _).1 <| point_injective (S n).regular
      ((S n).member _ _ (hn i hi)) ((S n).member _ _ (hn k hk)) he
  · apply (S n).cap.mono
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact (S n).point_mem _ _ (hn i hi)
  · exact fun {j i k} hj hi hk he => (S n).code_at _ (hh j hj i hi k hk he)

end Reads

end Drawing

end Directions.BandGap.Lift.Rank

