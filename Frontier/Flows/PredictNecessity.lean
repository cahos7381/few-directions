/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.PredictTails
public import Frontier.Windows.TwinLower

/-!
# A positive proportion of forced hidden slopes for any surviving two-speed component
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

def OneSpeed (x : State B) : Prop :=
  ∀ i j, (system B).speed x i = (system B).speed x j

theorem Quiet.one_of_two (hq : Quiet x) (ht : Typical x) (hs : (system B).Single x)
    (ha : (system B).Atomic x) (h₂ : ¬(system B).Three x) : OneSpeed x := by
  have hn (i j : ℤ) : ¬(system B).speed x j < (system B).speed x i := by
    intro hv
    obtain ⟨q,hq'⟩ := Flow.exchange_lower ht.moves hs ht.separates h₂ ha hv
    obtain ⟨T,hT,hT'⟩ := ((hq q).and_eventually hq').exists
    exact hT.not_ge hT'
  exact fun i j => le_antisymm (not_lt.mp (hn i j)) (not_lt.mp (hn j i))

theorem Weak.exclude_two (e : Weak h φ ν) {D : ℕ}
    (hl : SlowLines P D) (ht : ThinTraces P) (hh : ThinHinges P) :
    ∀ᵐ x ∂(ν : Measure (State B)), Duos x → ¬(system B).Three x → OneSpeed x := by
  filter_upwards [e.quiet ht hh,e.single,e.typical,e.atomic hl] with x hq hs hp ha hd h₂
  have hn : ¬Injective ((system B).speed x) :=
    fun hi => h₂ ⟨0,1,2,hi.ne (by decide),hi.ne (by decide),hi.ne (by decide)⟩
  exact (hq hd).one_of_two hp hs (ha hn) h₂

def ManyHinges (P : ℕ → Finset ℂ) : Prop :=
  ∃ H r : ℕ, ∀ R, ∃ᶠ n in atTop, (P n).card^2 < r*(hinges (P n) H R).card

theorem not_thin_iff_many : ¬ThinHinges P ↔ ManyHinges P := by
  simp only [ThinHinges,tails,sparse_at,ManyHinges,not_forall,not_exists,not_eventually,
    not_le]

theorem Weak.many_hinges (e : Weak h φ ν) {D : ℕ} (hl : SlowLines P D) (ht : ThinTraces P)
    (hu : ∃ᵐ x ∂(ν : Measure (State B)), Duos x ∧ ¬(system B).Three x ∧ ¬OneSpeed x) :
    ManyHinges P := by
  apply not_thin_iff_many.mp
  intro hh
  obtain ⟨x,⟨hd,h₂,h₁⟩,he⟩ := (hu.and_eventually (e.exclude_two hl ht hh)).exists
  exact h₁ (he hd h₂)

end Drawing

end Directions.BandGap.Lift.Rank.Wild
