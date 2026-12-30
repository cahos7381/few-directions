/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Windows.PacketCount
public import Frontier.Windows.DiffuseAtoms

/-!
# Polynomially long lines in every sufficiently deep finite readback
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
  {ν : ProbabilityMeasure (State B)} {x : State B} {S : ℕ → Sheet B} {w : ℕ → Tail.Window}

theorem no_test_zero : Rich.tests 0 = ∅ := by
  ext a
  simp [Rich.tests,Rich.ratios,Rich.doubling]
  tauto

theorem Reads.bare (h : Reads x S w) (hd : (system B).Travelling x) (N : ℕ) :
    ∀ᶠ n in atTop, ∃ D G, (system B).RayPlot x 0 N (bead S w n) D G := by
  refine h.plot_eventually hd (fun n => ?_) N
  simp [testPairs,no_test_zero,excluded]

def Packets (x : State B) : Prop :=
  ∀ L C q : ℕ, ∃ k : ℕ, ∀ᶠ T in atTop, ∀ {M : ℕ}, (M+1)^k < T →
    ∀ {S : ℕ → Sheet B} {w : ℕ → Tail.Window}, Reads x S w →
      ∀ᶠ n in atTop, q*((system B).observations x L ((C+1)*T) T
        (fun i => ¬(system B).LongLine x (bead S w n) ((C+1)*T) M i)).card < T^2

theorem packets (hp : (system B).FiniteSpeeds x) (he : (system B).Separated x)
    (hd : (system B).Travelling x) : Packets x := by
  intro L C q
  obtain ⟨k,hk⟩ := hp.long_lines he L C q
  refine ⟨k,?_⟩
  filter_upwards [hk] with T hT M hM S w hr
  filter_upwards [hr.bare hd ((C+1)*T)] with n hn
  obtain ⟨F,G,hF⟩ := hn
  exact hT hF hM

theorem Weak.packets (e : Weak h φ ν) (hl : SlowLines P D) :
    ∀ᵐ x ∂(ν : Measure (State B)), ¬Injective ((system B).speed x) → Packets x := by
  filter_upwards [e.finite_speeds hl,e.typical] with x hf ht hn
  exact Drawing.packets (hf hn) ht.separates ht.moves

end Drawing

end Directions.BandGap.Lift.Rank.Wild
