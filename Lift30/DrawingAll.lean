/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Background.Orders.Corona28Fold
public import Lift30.Background.Orders.Corona28Period
public import Lift30.BelowTwo
public import Lift30.Flows.ProjectionLinear
public import Lift30.Incidence.ElekesSix
public import Directions.Arithmetic.Arithmetic28Applications

/-!
# Reduction of the linear direction problem to recovery of horizontal coordinates
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift


open MeasureTheory Rank Rank.Projection Rank.Drawing
open Wiring Wiring.Sectors Literal

def Recovery : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] [NeZero μ]
      {F : Flow Ω} {X : Ω → ℤ → ℝ} {R : Ω → Ratios},
    F.Marked μ X R → F.Stationary μ → (∀ᵐ ω ∂μ, F.Single ω) →
      (∀ᵐ ω ∂μ, Function.Injective (F.speed ω)) →
      ∃ X', F.Marked μ X' R ∧ ∀ᵐ ω ∂μ, Function.Injective (X' ω)

open SpanCount Observers Views.Spread

theorem Recovery.concentration (hr : Recovery) (B D : ℕ) (hd : 2 ≤ D) :
    ∃ N : ℕ, ∀ P : Finset ℂ, LineBound P B → N ≤ P.card →
      (lines P).card ≤ D*P.card → Concentrated P := by
  by_contra! he
  obtain ⟨P,hp⟩ := linear_boards hd he
  obtain ⟨φ,ν,e⟩ := weak_subsequence hp
  have := e.active_nonzero
  obtain ⟨hm,hs,ht,_,hi⟩ := e.active
  obtain ⟨F,hF⟩ := e.rows e.paired (hr hm hs ht hi)
  exact no_rows _ (activeLaw ν) F hF

theorem Recovery.linear (hr : Recovery) : LinearChief := by
  intro D hd
  obtain ⟨N,hN⟩ := hr.concentration 2 D hd
  refine ⟨N+10^27*1^11*D^5+9000000*D^7+1,?_⟩
  intro P hg hn hm
  obtain ⟨X,hX,_,hc,hs⟩ := hN P (LineBound.of_general hg) (by omega) hm
  exact principal hg (by decide : 0 < 1) hd (by omega) (by omega) hm hX hc (by norm_num;omega)

theorem Recovery.bounded (hr : Recovery) (D B : ℕ) (hd : 2 ≤ D) :
    ∃ N : ℕ, ∀ P : Finset ℂ, LineBound P B → N ≤ P.card →
      (lines P).card ≤ D*P.card → ArbitraryChief P D := by
  obtain ⟨M,hM⟩ := hr.concentration B D hd
  obtain ⟨N,hN⟩ := hr.linear.dense hd (show 0 < 256 by decide)
  refine ⟨max M N,?_⟩
  intro P hb hn hm
  obtain ⟨X,hX,hg,_,hs⟩ := hM P hb (by omega) hm
  exact hN P (by omega) hm X hX hg hs

theorem LinearChief.seven (h : LinearChief) :
    ∃ N : ℕ, ∀ P : Finset ℂ, General P → N ≤ P.card →
      (lines P).card + 7 ≤ 2*P.card → EllipseOrCentre P := by
  obtain ⟨N,hN⟩ := h 2 le_rfl
  refine ⟨max 55002 N,?_⟩
  intro P hg hn hm
  exact seven_of_alternatives hg hm (Arithmetic.near_alternatives hg (by omega)
    (hN P hg (by omega) (by omega)) (by omega))

theorem LinearChief.seven_literal (h : LinearChief) :
    ∃ N : ℕ, ∀ P : Finset ℂ, NoThreeCollinear P → N ≤ P.card →
      (slopes P).card + 7 ≤ 2*P.card →
      ∃ T : ℂ ≃ᵃ[ℝ] ℂ, ∀ p ∈ P, T p = 0 ∨ ‖T p‖ = 1 := by
  obtain ⟨N,hN⟩ := h.seven
  refine ⟨N,fun P hg hn hm => hN P (no_three_iff.mp hg) hn ?_⟩
  rwa [card_slopes] at hm

end Directions.BandGap.Lift
