/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Ranks.RankSiteLaw

/-!
# A nonflat monotone coordinate with stationary increments escapes both ways
-/

@[expose] public section
open Filter MeasureTheory
open scoped Classical

namespace Directions.BandGap.Lift.Rank

def TwoEnds (u : ℤ → ℝ) : Prop := Tendsto u atTop atTop ∧ Tendsto u atBot atBot

variable {u : ℤ → ℝ} {ε : ℝ}

theorem has_rise (hu : Monotone u) (hn : ∃ i k, u i ≠ u k) :
    ∃ i : ℤ, u i < u (i+1) := by
  by_contra! hh
  have hr := antitone_int_of_succ_le hh
  obtain ⟨i,k,hne⟩ := hn
  rcases le_total i k with hl|hl
  · exact hne ((hu hl).antisymm (hr hl))
  exact hne ((hr hl).antisymm (hu hl))

theorem two_ends_of_rises (hu : Monotone u) (he : 0 < ε)
    (hf : ∃ᶠ i in atTop, ε < u (i+1)-u i)
    (hb : ∃ᶠ i : ℤ in atTop, ε < u (-i+1)-u (-i)) : TwoEnds u := by
  have h₁ (n : ℕ) : ∃ i, n*ε ≤ u i-u 0 := by
    induction n with
    | zero => exact ⟨0,by simp⟩
    | succ n ih =>
      obtain ⟨i,hi⟩ := ih
      obtain ⟨k,hk,hk'⟩ := frequently_atTop.mp hf i
      exact ⟨k+1,by push_cast; linarith only [hi,hu hk,hk']⟩
  have h₂ (n : ℕ) : ∃ i, n*ε ≤ u 0-u i := by
    induction n with
    | zero => exact ⟨0,by simp⟩
    | succ n ih =>
      obtain ⟨i,hi⟩ := ih
      obtain ⟨k,hk,hk'⟩ := frequently_atTop.mp hb (-i+1)
      refine ⟨-k,?_⟩
      push_cast
      linarith only [hi,hu (show -k+1 ≤ i by omega),hk']
  constructor
  · apply tendsto_atTop.mpr
    intro b
    obtain ⟨n,hn⟩ := exists_nat_gt ((b-u 0)/ε)
    obtain ⟨i,hi⟩ := h₁ n
    filter_upwards [eventually_ge_atTop i] with k hk
    linarith only [(div_lt_iff₀ he).mp hn,hi,hu hk]
  apply tendsto_atBot.mpr
  intro b
  obtain ⟨n,hn⟩ := exists_nat_gt ((u 0-b)/ε)
  obtain ⟨i,hi⟩ := h₂ n
  filter_upwards [eventually_le_atBot i] with k hk
  linarith only [(div_lt_iff₀ he).mp hn,hi,hu hk]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U : Ω → ℤ → ℝ}

def GapLaw (μ : Measure Ω) (U : Ω → ℤ → ℝ) : Prop :=
  ∀ ε : ℚ, Stationary μ (fun i => {ω | (ε:ℝ) < U ω (i+1)-U ω i})

theorem GapLaw.escapes (h : GapLaw μ U) :
    ∀ᵐ ω ∂μ, Monotone (U ω) → (∃ i k, U ω i ≠ U ω k) → TwoEnds (U ω) := by
  have hf := ae_all_iff.mpr fun ε : ℚ => (h ε).unbounded
  have hb := ae_all_iff.mpr fun ε : ℚ => (h ε).reflect.unbounded
  filter_upwards [hf,hb] with ω h₁ h₂ hu hn
  obtain ⟨i,hi⟩ := has_rise hu hn
  obtain ⟨ε,he,he'⟩ := exists_rat_btwn (sub_pos.mpr hi)
  exact two_ends_of_rises hu he (h₁ ε ⟨i,he'⟩) (h₂ ε ⟨-i,by simpa using he'⟩)

end Directions.BandGap.Lift.Rank
