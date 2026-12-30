/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Windows.BudgetVisible
public import Frontier.Windows.BudgetReach
public import Frontier.Windows.CapMarksBound

/-!
# Uniformly small families have arbitrarily large good observation windows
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

open Grid Corners Views Views.Spread Observers Wiring.Sectors

def ThinTraces (P : ℕ → Finset ℂ) : Prop :=
  ∀ r : ℕ, ∀ᶠ n in atTop, ∀ X, Full (P n) X → General X → r*X.card ≤ (P n).card

def tails (P : ℕ → Finset ℂ) (E : ℕ → ℕ → Finset (ℂ × ℂ)) : Prop :=
  ∀ r : ℕ, ∃ t, sparse_at P (E t) r

theorem ThinTraces.tails (hm : ThinTraces P) (h : Boards P B) {k : ℕ} (hk : 0 < k) :
    Drawing.tails P (fun t n => CapMarks.gpTagged (P n) k t) := by
  intro r
  refine ⟨4*r*toll k+1,?_⟩
  filter_upwards [hm (4*r)] with n hn
  exact (CapMarks.gp_small (h.regular n).sep (by have := h.large n; omega) hk
    (Nat.succ_pos _) (Nat.le_succ _) hn).le

variable {E : ℕ → ℕ → Finset (ℂ × ℂ)}

theorem Weak.tail_reach (e : Weak h φ ν) (hE : tails P E) (C q : ℕ) :
    ∀ᵐ x ∂(ν : Measure (State B)), ∃ t, ∃ᶠ T in atTop, reach h (budget P (E t) C q T) x := by
  rw [ae_iff]
  refine null_of_intensity (D := 1) fun p hp => ?_
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp
  rw [mul_comm,← le_div_iff₀ hp']
  obtain ⟨r,hr⟩ := h.price C q p
  obtain ⟨t,ht⟩ := hE r
  have hb : ∀ᶠ T in atTop, (ν : Measure (State B)).real
      {x | ¬reach h (budget P (E t) C q T) x} ≤ 1/(p:ℝ) := by
    filter_upwards [eventually_gt_atTop 0] with T hT
    exact e.reach_bound hp (hr _ ht T hT)
  apply le_trans _ (real_eventual_bound (by positivity) hb)
  exact measureReal_mono (fun x hx => not_frequently.mp (fun hf => hx ⟨t,hf⟩))

theorem Weak.tail_windows (e : Weak h φ ν) (hE : tails P E) :
    ∀ᵐ x ∂(ν : Measure (State B)), ∀ C q : ℕ, ∃ t,
      ∃ᶠ T in atTop, obtains h (budget P (E t) C q T) x := by
  refine ae_all_iff.mpr fun C => ae_all_iff.mpr fun q => ?_
  filter_upwards [e.tail_reach hE C q,e.deep,e.valid] with x hx hd hv
  obtain ⟨t,ht⟩ := hx
  exact ⟨t,ht.mono fun _ hr => hr.obtains hd hv⟩

end Drawing

end Directions.BandGap.Lift.Rank.Wild
