/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Scales.GatePass
public import Power31.Limit.PowerLimit

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Angles

open Wiring Rank.Projection Rank.Wild.Drawing
open scoped Pointwise

variable {P Z : Finset ℂ} {E : Finset (ℂ × ℂ)} {x y z u p : ℂ}
  {H S T k K q D L J b B : ℕ} {A F Λ α : ℝ}

/-- A scale suitable for testing a positive density of observations.
No assumption on the witnesses is made in this definition. -/
def ChoiceAt (P : Finset ℂ) (H B q d J k M : ℕ) (A : ℝ) : Prop :=
  ∀ E ⊆ P.offDiag, P.card^2 ≤ q*E.card →
    ∃ U ⊆ E, P.card^2 ≤ d*U.card ∧ ∃ T S, (B+1)^M < S ∧ S ≤ P.card ∧
      S ≤ J*k*T ∧ Gate P U H T S k A 4

/-- One common observer constant J, chosen before the line multiplicity k. -/
def ScaleChoice (P : ℕ → Finset ℂ) (B : ℕ → ℕ) : Prop :=
  ∀ {A : ℝ}, 1 ≤ A → ∀ (q : ℕ) {H : ℕ → ℕ}, Subpower H (fun n => (P n).card) →
    ∃ d J : ℕ, ∀ k : ℕ, 0 < k → ∀ M : ℕ, ∀ᶠ n in atTop,
      ChoiceAt (P n) (H n) (B n) q d J k M A

def RatioSmall (P : ℕ → Finset ℂ) : Prop :=
  ∀ {A α : ℝ}, 1 ≤ A → α ≠ 0 → α ≠ 1 → ∀ (q : ℕ) {H : ℕ → ℕ},
    Subpower H (fun n => (P n).card) → ∀ᶠ b in atTop, ∀ᶠ n in atTop,
      q*((P n).offDiag.filter fun e => RatioAt (P n) e.1 e.2 b (H n) A α).card < (P n).card^2

def LineSmall (P : ℕ → Finset ℂ) : Prop :=
  ∀ {A : ℝ}, 1 ≤ A → ∀ (q : ℕ) {H : ℕ → ℕ},
    Subpower H (fun n => (P n).card) → ∀ᶠ k in atTop, ∀ᶠ n in atTop,
      q*((P n).offDiag.filter fun e => LineAt (P n) e.1 e.2 k (H n) A).card < (P n).card^2

section Limits
variable {P : ℕ → Finset ℂ} {B : ℕ → ℕ}

theorem ScaleChoice.ratio (hc : ∀ n, Rank.Projection.Clean (P n))
    (hb : ∀ n, LineBound (P n) (B n)) (hd : ∀ n, (lines (P n)).card ≤ D*(P n).card)
    (h : ScaleChoice P B) : RatioSmall P := by
  intro A α hA hα hα' q H hH
  obtain ⟨d,J,hj⟩ := h hA q hH
  obtain ⟨M,hm⟩ := ratio_flex d D J
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (64*(A*4)))] with b hlarge
  filter_upwards [hj 1 (by decide) M] with n hn
  by_contra! hf
  let E := (P n).offDiag.filter fun e => RatioAt (P n) e.1 e.2 b (H n) A α
  have he : E ⊆ (P n).offDiag := filter_subset ..
  obtain ⟨U,hU,hd',T,S,hs,hs',hJ,hg⟩ := hn E he hf
  rw [Nat.mul_one] at hJ
  have hu := hU.trans he
  exact (hm hα hα' (hc n) (hb n) (hd n) hs hs' hJ hu
    (hg.ratios (hc n) hu hA hlarge (fun _ h => (mem_filter.mp (hU h)).2))).not_ge hd'

theorem ScaleChoice.line (hc : ∀ n, Rank.Projection.Clean (P n))
    (hb : ∀ n, LineBound (P n) (B n)) (hd : ∀ n, (lines (P n)).card ≤ D*(P n).card)
    (h : ScaleChoice P B) : LineSmall P := by
  intro A hA q H hH
  obtain ⟨d,J,hj⟩ := h hA q hH
  obtain ⟨K₀,hk⟩ := line_transfer d D J 1
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (64*(A*4))),eventually_ge_atTop K₀,eventually_gt_atTop 0]
    with k hlarge h₀ hpos
  filter_upwards [hj k hpos (k+1)] with n hn
  by_contra! hf
  let E := (P n).offDiag.filter fun e => LineAt (P n) e.1 e.2 k (H n) A
  have he : E ⊆ (P n).offDiag := filter_subset ..
  obtain ⟨U,hU,hd',T,S,hs,hs',hJ,hg⟩ := hn E he hf
  have hu := hU.trans he
  have hS : k*B n ≤ S := by
    apply le_trans _ hs.le
    by_cases hB : B n = 0
    · rw [hB,mul_zero];exact Nat.zero_le _
    rw [pow_succ]
    exact Nat.mul_le_mul (Nat.lt_pow_self (by omega)).le (Nat.le_succ _)
  exact (hk (hc n) (hb n) (hd n) h₀ hS hg.positive hs' hJ hu
    (hg.lines (hc n) hu hA hlarge (fun _ h => (mem_filter.mp (hU h)).2))).not_ge hd'

theorem of_small (hr : RatioSmall P) (hl : LineSmall P) : ObserverBounds P := by
  constructor
  · intro A Λ α _ hΛ hα hα' L q H hH
    obtain ⟨b,hb⟩ := (hr hΛ hα hα' q hH).exists
    refine ⟨b,?_⟩
    filter_upwards [hb] with n hn
    apply lt_of_le_of_lt _ hn
    refine Nat.mul_le_mul_left _ (card_le_card ?_)
    intro e he
    obtain ⟨he,_,h⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨he,h⟩
  intro A Λ _ hΛ L q H hH
  obtain ⟨m,hm⟩ := eventually_atTop.mp (hl hΛ q hH)
  refine ⟨m,fun k hk => ?_⟩
  filter_upwards [hm k hk] with n hn
  apply lt_of_le_of_lt _ hn
  refine Nat.mul_le_mul_left _ (card_le_card ?_)
  intro e he
  obtain ⟨he,_,h⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨he,h⟩

theorem ScaleChoice.observers (hc : ∀ n, Rank.Projection.Clean (P n))
    (hb : ∀ n, LineBound (P n) (B n)) (hd : ∀ n, (lines (P n)).card ≤ D*(P n).card)
    (h : ScaleChoice P B) : ObserverBounds P :=
  of_small (h.ratio hc hb hd) (h.line hc hb hd)

end Limits
end Directions.BandGap.Lift.Angles
