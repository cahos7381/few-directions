/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Windows.BudgetRead

/-!
# Almost every limit sees a sparse exceptional trace at unbounded scales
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

variable {E : ℕ → ℕ → Finset (ℂ × ℂ)}

def TraceWindows (h : Boards P B) (x : State B) : Prop :=
  ∀ k, 0 < k → ∀ C q : ℕ, ∃ t, ∃ᶠ T in atTop,
    ∃ (p : ℕ → ℕ) (w : ℕ → Tail.Window), Reads x (sheet h ∘ p) w ∧
      Tendsto p atTop atTop ∧ (∀ i, w i ∈ box (P (p i))) ∧
        ∀ᶠ i in atTop, q*(observed x (bead (sheet h ∘ p) w i)
          (CapMarks.gpTagged (P (p i)) k t) ((C+1)*T) T).card < T^2

theorem Weak.trace_windows (e : Weak h φ ν) (hm : ThinTraces P) :
    ∀ᵐ x ∂(ν : Measure (State B)), TraceWindows h x := by
  unfold TraceWindows
  refine ae_all_iff.mpr fun k => ae_all_iff.mpr fun hk => ?_
  filter_upwards [e.tail_windows (hm.tails h hk),e.typical] with x hb hd C q
  obtain ⟨t,ht⟩ := hb C q
  refine ⟨t,ht.mono fun T hT => ?_⟩
  obtain ⟨p,w,hr,hp,hw⟩ := hT
  refine ⟨p,w,hr,hp,fun i => (hw i).1,?_⟩
  filter_upwards [hr.observed_le hd.moves (show T ≤ (C+1)*T by nlinarith)] with i hi
  exact lt_of_le_of_lt (Nat.mul_le_mul_left q (hi _)) (hw i).2

def missingDuo (x : State B) (Q : ℤ → ℂ) (N T H : ℕ) :=
  ((system B).exchanges x N T).filter fun p => ¬(system B).Duo x Q N H p.1 p.2

theorem missingDuo_le (x : State B) (Q : ℤ → ℂ) (X : Finset ℂ) (N T H k t : ℕ) :
    (missingDuo x Q N T H).card ≤
      (observed x Q (CapMarks.gpTagged X k t) N T).card +
        ((system B).skipped x Q X N T H k t).card := by
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro z hz
  obtain ⟨he,hh⟩ := mem_filter.mp hz
  by_cases hm : (Q z.1,Q z.2) ∈ CapMarks.gpTagged X k t
  · exact mem_union.mpr (.inl (mem_filter.mpr ⟨he,hm⟩))
  exact mem_union.mpr (.inr (mem_filter.mpr ⟨he,hm,hh⟩))

end Drawing

end Directions.BandGap.Lift.Rank.Wild
