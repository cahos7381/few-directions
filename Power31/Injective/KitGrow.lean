/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Injective.KitMarks

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average

namespace Drawing
variable {B : ℝ} {x : State B} {μ : Measure (State B)}

variable {z u : ℤ → ℝ} {i k j : ℤ}


open _root_.Lift30
open Rich.Witness

namespace Bands
variable {L : ℝ} {d m n K : ℕ} {J : Finset ℤ}
  {a b : labels x L} {p q r : people x L} {P : Finset (people x L)}

variable {Z S : ℝ}

namespace Kit
variable {D : Kit x L} {n : ℕ}

variable {W : Set (labels x L)} {Y : Set (people x L)} {C : Fin 6 → Finset (people x L)}
  {i₀ i₁ i₂ : Fin 6} {f : Fin 6 → people x L}

variable {A U : people x L → ℝ} {c : labels x L → ℝ} {H R : ℝ}

theorem enlarge (D : Kit x L) (hd : tangent x L A U c) (hR : (D.start:ℝ) ≤ R) (hH : 0 ≤ H)
    (hbound : D.Bound c R H) :
    D.Bound c (R/shrinkFactor D.g) (growthFactor D.g D.gap * H) := by
  intro k hk ht
  rcases le_or_gt |whenAt x L k| R with hs | hs
  · exact (hbound k hk hs).trans
      (le_mul_of_one_le_left hH (growth_ge_one D.centers.scale.pos D.gap_pos))
  apply D.meeting_bound hd hk (hR.trans_lt hs) hH
  have hle := (le_div_iff₀' (shrink_pos D.centers.scale.small)).mp ht
  exact fun i hi hi' => hbound i hi (hi'.trans hle)

theorem enlarge_pow (D : Kit x L) (hd : tangent x L A U c) (hR : (D.start:ℝ) ≤ R) (hH : 0 ≤ H)
    (hbound : D.Bound c R H) (n : ℕ) :
    D.Bound c ((1/shrinkFactor D.g)^n*R) ((growthFactor D.g D.gap)^n*H) := by
  have hpos := shrink_pos D.centers.scale.small
  have h₁ : 1 < 1/shrinkFactor D.g :=
    (one_lt_div hpos).mpr (shrink_lt D.centers.scale.pos)
  have h₂ := growth_ge_one D.centers.scale.pos D.gap_pos
  induction n with
  | zero => simpa using hbound
  | succ n ih =>
    have hs : (D.start:ℝ) ≤ (1/shrinkFactor D.g)^n*R :=
      hR.trans (le_mul_of_one_le_left (D.start_pos.le.trans hR) (one_le_pow₀ h₁.le))
    have hn : 0 ≤ (growthFactor D.g D.gap)^n*H :=
      mul_nonneg (pow_nonneg (zero_le_one.trans h₂) n) hH
    have hb := D.enlarge hd hs hn ih
    rw [pow_succ',pow_succ',mul_assoc,mul_assoc,one_div,inv_mul_eq_div]
    simpa only [one_div] using hb

/-- A single constant suffices for every large radius and every tangent
solution. No subsequence of good radii is needed. -/
theorem uniform_enlargement (D : Kit x L) (C : ℝ) :
    ∃ E : ℝ, 1 ≤ E ∧
      ∀ (A U : people x L → ℝ) (c : labels x L → ℝ), tangent x L A U c →
      ∀ R H, (D.start:ℝ) ≤ R → 0 ≤ H → D.Bound c R H →
        D.Bound c (C*R) (E*H) := by
  have hpos := shrink_pos D.centers.scale.small
  have h₁ : 1 < 1/shrinkFactor D.g :=
    (one_lt_div hpos).mpr (shrink_lt D.centers.scale.pos)
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt C h₁
  refine ⟨(growthFactor D.g D.gap)^n,one_le_pow₀ (growth_ge_one D.centers.scale.pos D.gap_pos),?_⟩
  intro A U c hd R H hR hH hb k hk ht
  exact D.enlarge_pow hd hR hH hb n k hk
    (ht.trans (mul_le_mul_of_nonneg_right hn.le (D.start_pos.le.trans hR)))

end Kit

end Bands
end Drawing
end Directions.BandGap.Lift.Rank.Wild
