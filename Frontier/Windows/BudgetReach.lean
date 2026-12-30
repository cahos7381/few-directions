/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.WildSelect

/-!
# Quantitative choice of physical readouts in a stationary limit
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
open Projection (spot)
variable {P : ℕ → Finset ℂ} {h : Boards P B} {φ : ℕ → ℕ}
  {ν : ProbabilityMeasure (State B)} {x : State B} {S : ℕ → Sheet B} {w : ℕ → Tail.Window}

theorem real_eventual_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {F : ℕ → α → Prop} {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ᶠ n in atTop, μ.real {x | F n x} ≤ c) :
    μ.real {x | ∀ᶠ n in atTop, F n x} ≤ c := by
  let A (N : ℕ) : Set α := {x | ∀ n ≥ N, F n x}
  have hm : Monotone A := fun _ _ h x hx n hn => hx n (h.trans hn)
  have he : {x | ∀ᶠ n in atTop, F n x} = ⋃ N, A N := by
    ext
    rw [Set.mem_iUnion]
    exact eventually_atTop
  rw [he,measureReal_def,hm.measure_iUnion]
  apply ENNReal.toReal_le_of_le_ofReal hc
  apply iSup_le
  intro N
  obtain ⟨n,hn,hb⟩ := (hf.and (eventually_ge_atTop N)).exists
  exact (measure_mono (show A N ⊆ {x | F n x} from fun x hx => hx n hb)).trans
    (by
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ {x | F n x})]
      exact ENNReal.ofReal_le_ofReal hn)

def obtains (h : Boards P B) (G : ℕ → Tail.Window → Prop) (x : State B) : Prop :=
  ∃ (p : ℕ → ℕ) (w : ℕ → Tail.Window), Reads x (sheet h ∘ p) w ∧
    Tendsto p atTop atTop ∧ ∀ i, w i ∈ box (P (p i)) ∧ G (p i) (w i)

def reach (h : Boards P B) (G : ℕ → Tail.Window → Prop) (x : State B) : Prop :=
  ∀ L, x ∈ closure (choices h (fun _ => G) L)

theorem reach.obtains {G : ℕ → Tail.Window → Prop} (hx : reach h G x)
    (hd : Deep x) (hv : Valid x.1) : obtains h G x := by
  have hh (L : ℕ) : ∃ n, ∃ w ∈ box (P n), L ≤ n ∧ G n w ∧
      dist x ((sheet h n).state w) < 1/((L:ℝ)+1) := by
    obtain ⟨y,⟨n,hn,w,hw,hg,rfl⟩,hy⟩ := Metric.mem_closure_iff.mp (hx L)
      (1/((L:ℝ)+1)) (by positivity)
    exact ⟨n,w,hw,hn,hg,hy⟩
  choose p w hw hl hg he using hh
  refine ⟨p,w,⟨hd,hv,?_⟩,tendsto_atTop_mono hl tendsto_id,fun L => ⟨hw L,hg L⟩⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually
    (gt_mem_nhds hε)] with L hL
  rw [dist_comm]
  exact (he L).trans hL

theorem Weak.reach_bound (e : Weak h φ ν) {G : ℕ → Tail.Window → Prop}
    {p : ℕ} (hp : 0 < p)
    (hg : ∀ᶠ n in atTop, p * #{v ∈ box (P n) | ¬G n v} ≤ (box (P n)).card) :
    (ν : Measure (State B)).real {x | ¬reach h G x} ≤ 1/(p:ℝ) := by
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp
  let A (L : ℕ) := (closure (Drawing.choices h (fun _ => G) L))ᶜ
  have hs : {x | ¬reach h G x} ⊆ {x | ∀ᶠ L in atTop, x ∈ A L} := by
    intro x hx
    obtain ⟨L,hL⟩ := not_forall.mp hx
    filter_upwards [eventually_ge_atTop L] with i hi
    intro he
    exact hL (closure_mono (by
      rintro y ⟨n,hn,v,hv,hg,rfl⟩
      exact ⟨n,hi.trans hn,v,hv,hg,rfl⟩) he)
  apply (measureReal_mono hs).trans
  apply real_eventual_bound (by positivity)
  refine Eventually.of_forall fun L => ?_
  have ho : IsOpen (A L) := isClosed_closure.isOpen_compl
  apply e.open_upper ho (by positivity)
  filter_upwards [hg,eventually_ge_atTop L] with n hn hL
  have hb : 0 < ((box (P n)).card : ℝ) := by exact_mod_cast (box_pos h n).card_pos
  rw [run_mass h n ho.measurableSet,div_le_div_iff₀ hb hp',one_mul,mul_comm]
  rw [← Nat.cast_mul, Nat.cast_le]
  refine (Nat.mul_le_mul_left p (card_le_card ?_)).trans hn
  intro v hv
  simp only [mem_filter] at hv ⊢
  exact ⟨hv.1, fun hg => hv.2 (subset_closure ⟨n,hL,v,hv.1,hg,rfl⟩)⟩

end Drawing

end Directions.BandGap.Lift.Rank.Wild
