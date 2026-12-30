/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Windows.PacketPairCount
public import Frontier.Windows.PacketWeak

/-!
# A uniform paired alternative for genuine readbacks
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
variable {P : ℕ → Finset ℂ} {D : ℕ} {h : Boards P B} {φ : ℕ → ℕ}
  {ν : ProbabilityMeasure (State B)} {x : State B}

def Pairs (x : State B) : Prop :=
  ∀ L C q : ℕ, ∃ H M : ℕ, 0 < M ∧ ∀ K : ℕ, ∀ᶠ T in atTop,
    ∀ {R : ℕ}, M*R < T → ∀ {S : ℕ → Sheet B} {w : ℕ → Tail.Window}, Reads x S w →
      ∀ᶠ n in atTop, q*((system B).unpaired x (bead S w n) L ((C+1)*T) T H K M R).card < T^2

theorem paired_rows (hp : (system B).FiniteSpeeds x) (he : (system B).Separated x)
    (hd : (system B).Travelling x) : Pairs x := by
  intro L C q
  obtain ⟨H,M,hm,hk⟩ := hp.coupled he L C q
  refine ⟨H,M,hm,?_⟩
  intro K
  filter_upwards [hk K] with T hT R hR S w hr
  filter_upwards [hr.bare hd ((C+1)*T)] with n hn
  obtain ⟨F,G,hF⟩ := hn
  exact hT hF hR

theorem Weak.paired_rows (e : Weak h φ ν) (hl : SlowLines P D) :
    ∀ᵐ x ∂(ν : Measure (State B)), ¬Injective ((system B).speed x) → Pairs x := by
  filter_upwards [e.finite_speeds hl,e.typical] with x hf ht hn
  exact Drawing.paired_rows (hf hn) ht.separates ht.moves

end Drawing

end Directions.BandGap.Lift.Rank.Wild
