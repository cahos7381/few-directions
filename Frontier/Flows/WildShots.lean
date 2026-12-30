/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.WildSiteLaw

/-!
# Simultaneous control at the two ends of every long interval
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average

variable {d : Matrix} {v : ℤ → ℝ}

theorem Flow.Stationary.windows {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {P : Flow Ω} (hs : P.Stationary μ) (hi : Integrable P.stepSize μ) :
    ∀ᵐ ω ∂μ, Windows (P.grid ω) (P.speed ω) (P.speed ω) := by
  have h : MarkLaw μ P.grid P.speed := by
    refine ⟨hs.measurable_speed,fun j i =>
      (measurable_of_countable fun z : ℤ => (z:ℝ)).comp (hs.ranks j i),?_⟩
    intro k
    refine ⟨_,hs.space k,Eventually.of_forall fun ω i => ?_⟩
    rw [P.speed_spatial,add_comm k i]
    refine ⟨rfl,fun j => ?_⟩
    change P.rank _ _ _ = _ + P.rank _ _ _
    rw [P.spatial,add_sub_cancel]
  filter_upwards [h.windows,hs.drifts hi] with ω hw hd
  exact hw _ hd

structure Shot (d : Matrix) (v : ℤ → ℝ) (n : ℕ) (i : ℤ) (a w δ : ℝ) : Prop where
  drift : |v i-w| ≤ δ
  left : |(d.rank (-(n:ℤ)) i:ℝ)-a*n| ≤ δ*n
  right : |(d.rank n i:ℝ)-(a+2*w)*n| ≤ δ*n

def CanAim (d : Matrix) (v : ℤ → ℝ) :=
  ∀ (i : ℤ) (a δ : ℝ), 0 < δ → δ < a+v i →
    ∀ᶠ n : ℕ in atTop, ∃ k, Shot d v n k a (v i) δ

theorem Windows.canAim (h : Windows d v v) : CanAim d v := by
  intro i a δ he ha
  obtain ⟨N,hN,_⟩ := h i (δ/2) (half_pos he)
  filter_upwards [hN (a+v i) (a+v i+δ/2) (he.trans ha) (by linarith),eventually_ge_atTop N]
    with n hn hN'
  obtain ⟨k,hk,hk',hv,he'⟩ := hn
  have hl := he' (-(n:ℤ)) (by simpa)
  have hr := he' n (by simpa)
  simp only [Int.cast_neg,Int.cast_natCast,abs_neg,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) _)] at hl hr
  rw [abs_le] at hl hr
  have hp := mul_nonneg he.le (Nat.cast_nonneg (α:=ℝ) n)
  refine ⟨k,hv.trans (by linarith),abs_le.mpr ?_,abs_le.mpr ?_⟩
  all_goals constructor <;> linarith only [hl,hr,hp,hk,hk']

def Matrix.rev (d : Matrix) : Matrix where
  rank j := d.rank (-j)
  hit i k := -(d.hit i k)-1

theorem CanAim.rev (h : CanAim d v) : CanAim d.rev (-v) := by
  intro i a δ he ha
  rw [Pi.neg_apply] at ha ⊢
  filter_upwards [h i (a-2*v i) δ he (by linarith)] with n hn
  obtain ⟨k,hk⟩ := hn
  refine ⟨k,?_,?_,?_⟩
  · rw [Pi.neg_apply, ← neg_sub', abs_neg]
    exact hk.drift
  · simp only [Matrix.rev,neg_neg]
    simpa only [sub_add_cancel] using hk.right
  simp only [Matrix.rev,mul_neg,← sub_eq_add_neg]
  exact hk.left

end Directions.BandGap.Lift.Rank.Wild
