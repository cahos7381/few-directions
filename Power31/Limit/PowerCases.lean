/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Limit.PowerBoards
public import Power31.Limit.StepEnd

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild.Drawing

open MeasureTheory Topology Function Average
open Wild.Paths Projection.Raw Wiring
open Projection (spot point point_place place_live live Wide pairs Clean pair_iff)

open Literal

/-- An event of exactly two distinct asymptotic velocities. -/
def TwoCase {B : ℝ} (x : State B) : Prop := ¬(system B).Three x ∧ ¬OneSpeed x

/-- A non-injective sample with three or more distinct velocities.
All present velocities have positive individual frequencies. -/
def RepeatCase {B : ℝ} (x : State B) : Prop :=
  (system B).Three x ∧ ¬Injective ((system B).speed x) ∧ (system B).Atomic x

/-- A sample with injective velocity in which some physical reversal
has a particle with two different partners. -/
def SimpleBreak {B : ℝ} (x : State B) : Prop :=
  Injective ((system B).speed x) ∧ ¬(system B).UniquePartners x

variable {D : ℕ} {B : ℝ} {P : ℕ → Finset ℂ} {h : Boards P B} {φ : ℕ → ℕ}
  {ν : ProbabilityMeasure (State B)}

theorem Weak.power_cases (e : Weak h φ ν) (hd : 0 < D) (hs : SlowLines P D)
    (hw : ∀ n, Wide (P n)) :
    (∃ᵐ x ∂(ν : Measure (State B)), TwoCase x) ∨
    (∃ᵐ x ∂(ν : Measure (State B)), RepeatCase x) ∨
    (∃ᵐ x ∂(ν : Measure (State B)), SimpleBreak x) := by
  by_contra he
  rw [not_or,not_or] at he
  obtain ⟨ht,hr,hi⟩ := he
  have h₁ := not_frequently.mp ht
  have h₂ := not_frequently.mp hr
  have h₃ := not_frequently.mp hi
  apply e.several hd hs hw
  filter_upwards [h₁,h₂,h₃,e.no_simple,e.atomic hs] with x ht hr hi hn ha hx
  have hthree : (system B).Three x := Classical.byContradiction fun hh => ht ⟨hh,hx⟩
  by_cases hu : Injective ((system B).speed x)
  · exact hi ⟨hu,hn hu⟩
  exact hr ⟨hthree,hu,ha hu⟩

/-- The three alternatives are relative to one common subsequence and one
common probability law. This statement does not assume a branch exclusion. -/
theorem power_obstruction (hd : 2 ≤ D) (hf : ¬PowerChief D) :
    ∃ (P : ℕ → Finset ℂ) (h : Boards P 524288) (φ : ℕ → ℕ)
      (ν : ProbabilityMeasure (State 524288)),
      SlowLines P D ∧ ThinTraces P ∧ Weak h φ ν ∧
      ((∃ᵐ x ∂(ν : Measure (State 524288)), TwoCase x) ∨
        (∃ᵐ x ∂(ν : Measure (State 524288)), RepeatCase x) ∨
        (∃ᵐ x ∂(ν : Measure (State 524288)), SimpleBreak x)) := by
  obtain ⟨P,h,hs,ht,hw⟩ := counter_boards hd hf
  obtain ⟨φ,ν,e⟩ := weak_subsequence h
  exact ⟨P,h,φ,ν,hs,ht,e,e.power_cases (by omega : 0 < D) hs hw⟩

def Excluded (D : ℕ) (A : State 524288 → Prop) : Prop :=
  ∀ {P : ℕ → Finset ℂ} {h : Boards P 524288} {φ : ℕ → ℕ}
    {ν : ProbabilityMeasure (State 524288)}, Weak h φ ν → SlowLines P D →
    ThinTraces P → ∀ᵐ x ∂(ν : Measure (State 524288)), ¬A x

theorem of_exclusions (hd : 2 ≤ D) (ht : Excluded D TwoCase)
    (hr : Excluded D RepeatCase) (hi : Excluded D SimpleBreak) : PowerChief D := by
  by_contra hf
  obtain ⟨P,h,φ,ν,hs,hx,e,ht'|hr'|hi'⟩ := power_obstruction hd hf
  · exact ht' (ht e hs hx)
  · exact hr' (hr e hs hx)
  exact hi' (hi e hs hx)

/-- Literal consequence of the line-or-principal assertion. -/
theorem PowerChief.elekes (hp : PowerChief D) :
    ∃ k N : ℕ, 0 < k ∧ ∀ P : Finset ℂ, N ≤ P.card → (slopes P).card ≤ D*P.card →
      ∃ X ⊆ P, P.card ≤ X.card^k ∧ QuadraticTrace X ∧
        (NoThreeCollinear X ∨ Collinear ℝ (X : Set ℂ)) := by
  obtain ⟨k,N,hk,h⟩ := hp
  refine ⟨k+1,N+4*D+6,by omega,?_⟩
  intro P hn hm
  rw [card_slopes] at hm
  rcases h P (by omega) hm with ⟨X,hX,hg,hc,hl,_⟩|⟨X,hX,hc,hl⟩
  · refine ⟨X,hX,?_,quadratic_of_general hg (by omega) hc, Or.inl (no_three_iff.mpr hg)⟩
    have hx : P.card ≤ 2*X.card := by omega
    exact hx.trans ((Nat.mul_le_mul_right _ (show 2 ≤ X.card by omega)).trans
      (by rw [←pow_two]; exact Nat.pow_le_pow_right (by omega) (by omega)))
  have hx : 0 < X.card := by
    by_contra! hh
    rw [Nat.eq_zero_of_le_zero hh,zero_pow hk.ne'] at hl
    omega
  exact ⟨X,hX,hl.trans (Nat.pow_le_pow_right hx (Nat.le_succ k)),
    (parallel_of_line hc).quadratic,Or.inr hc⟩

end Directions.BandGap.Lift.Rank.Wild.Drawing
