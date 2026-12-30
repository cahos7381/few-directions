/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.WildMarks

/-!
# Simultaneous readback after discarding events of zero density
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

variable {P : ℕ → Finset ℂ} {h : Boards P B} {φ : ℕ → ℕ}
  {ν : ProbabilityMeasure (State B)}

def Keep := ℕ → ℕ → Tail.Window → Prop

def Large (P : ℕ → Finset ℂ) (G : Keep) : Prop :=
  ∀ L q : ℕ, ∀ᶠ n in atTop,
    q * #{w ∈ box (P n) | ¬G L n w} ≤ (box (P n)).card

def choices (h : Boards P B) (G : Keep) (L : ℕ) : Set (State B) :=
  {x | ∃ n, L ≤ n ∧ ∃ w ∈ box (P n), G L n w ∧ (sheet h n).state w = x}

theorem Weak.choices (e : Weak h φ ν) {G : Keep} (hG : Large P G) (L : ℕ) :
    ∀ᵐ x ∂(ν : Measure (State B)), x ∈ closure (Drawing.choices h G L) := by
  let A := (closure (Drawing.choices h G L))ᶜ
  have ho : IsOpen A := isClosed_closure.isOpen_compl
  rw [ae_iff]
  change (ν : Measure (State B)) A = 0
  refine null_of_intensity (D := 1) fun q hq => ?_
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  rw [mul_comm,← le_div_iff₀ hq']
  apply e.open_upper ho (by positivity)
  filter_upwards [hG L q,eventually_ge_atTop L] with n hn hL
  have hp : 0 < ((box (P n)).card : ℝ) := by exact_mod_cast (box_pos h n).card_pos
  rw [run_mass h n ho.measurableSet,div_le_div_iff₀ hp hq',one_mul,mul_comm]
  rw [← Nat.cast_mul, Nat.cast_le]
  refine (Nat.mul_le_mul_left q (card_le_card ?_)).trans hn
  intro w hw
  simp only [mem_filter] at hw ⊢
  exact ⟨hw.1, fun hg => hw.2 (subset_closure ⟨n,hL,w,hw.1,hg,rfl⟩)⟩

theorem Weak.deep (e : Weak h φ ν) :
    ∀ᵐ x ∂(ν : Measure (State B)), Deep x := by
  refine ae_all_iff.mpr fun w => ?_
  filter_upwards [(e.stationary.root w.1 w.2).quasiMeasurePreserving.ae e.interior] with x hx
  rw [root_eq] at hx
  simpa only [flag,shift,add_zero,Prod.mk.eta] using hx

theorem Weak.select (e : Weak h φ ν) {G : Keep} (hG : Large P G) :
    ∀ᵐ x ∂(ν : Measure (State B)), ∃ (p : ℕ → ℕ) (w : ℕ → Tail.Window),
      Reads x (sheet h ∘ p) w ∧ Tendsto p atTop atTop ∧
        ∀ L, w L ∈ box (P (p L)) ∧ G L (p L) (w L) := by
  filter_upwards [e.deep,e.valid,ae_all_iff.mpr (e.choices hG)] with x hd hv hx
  have hh (L : ℕ) : ∃ n, ∃ w ∈ box (P n), L ≤ n ∧ G L n w ∧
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

end Drawing

end Directions.BandGap.Lift.Rank.Wild
