module

public import Directions.Rotation.Volterra27Polynomial

/-!
# A finite-mesh comparison for the cumulative mass variable
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace Directions.Volterra

open Slab Trace

variable {x X U : ℝ → ℝ} {A a b : ℝ}

/-- A backwards step at a putative point below the polynomial barrier. -/
theorem lower_step {d ε : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hab : b < a)
    (he : 0 < ε) (hstep : 5 * (a-b) ≤ ε)
    (hd : a / 2 ≤ (1-a)*d + U a)
    (hs : (a-b) * (d - 5*(a-b)) ≤ U a - U b)
    (hprev : barrier b ≤ U b + ε) :
    barrier a ≤ U a + ε := by
  by_contra! h
  have h₁ : slopeBound a + ε < d := by
    by_contra! h'
    linarith only [barrier_slope ha, h, hd, mul_nonneg ha he.le,
      mul_le_mul_of_nonneg_left h' (sub_nonneg.mpr ha')]
  have h₂ : slopeBound a < d - 5*(a-b) := by linarith
  linarith only [hprev, h, barrier_secant ha hb, hs,
    mul_lt_mul_of_pos_left h₂ (sub_pos.mpr hab)]

/-- Derive a differential comparison using only backwards secants.
No differentiability of the original quantile functions is required. -/
theorem barrier_le (hA : A ≤ 1) (hz : U 0 = 0)
    (hd : ∀ a ∈ Icc 0 A, ∃ d : ℝ, a / 2 ≤ (1-a)*d + U a ∧
      ∀ b ∈ Icc 0 a, (a-b) * (d - 5*(a-b)) ≤ U a - U b)
    (ha : a ∈ Icc 0 A) : barrier a ≤ U a := by
  apply le_of_forall_pos_le_add
  intro ε he
  have h (n : ℕ) : ∀ c ∈ Icc (0:ℝ) A, c ≤ n * (ε / 5) → barrier c ≤ U c + ε := by
    induction n with
    | zero =>
      intro c hc hb
      rw [Nat.cast_zero, zero_mul] at hb
      rw [hb.antisymm hc.1, hz, barrier_zero]
      exact le_add_of_nonneg_right he.le
    | succ n ih =>
      intro c hc hb
      rcases hc.1.eq_or_lt with hc' | hc'
      · rw [← hc', hz, barrier_zero]
        exact le_add_of_nonneg_right he.le
      let b := max 0 (c - ε / 5)
      have b₀ : 0 ≤ b := le_max_left _ _
      have b₁ : b < c := max_lt hc' (sub_lt_self _ (by positivity))
      have bn : b ≤ n * (ε / 5) := by
        rw [Nat.cast_succ] at hb
        exact max_le (by positivity) (by linarith)
      obtain ⟨d, hd', hs⟩ := hd c hc
      have hstep : 5 * (c-b) ≤ ε := by
        linarith only [show c-ε/5 ≤ b from le_max_right _ _]
      exact lower_step hc.1 (hc.2.trans hA) b₀ b₁ he hstep hd'
        (hs b ⟨b₀, b₁.le⟩) (ih b ⟨b₀, b₁.le.trans hc.2⟩ bn)
  obtain ⟨n, hn⟩ := exists_nat_gt (a / (ε / 5))
  exact h n a ha ((div_lt_iff₀ (by positivity : 0 < ε / 5)).mp hn).le

/-- Undo the dyadic difference. The missing term after n steps is bounded by
2⁻ⁿ times the square of the argument. -/
theorem poly_le (hA : A ≤ 1) (hp : ∀ a ∈ Icc 0 A, 0 ≤ X a)
    (hd : ∀ a ∈ Icc 0 A, barrier a ≤ X a - 2*X (a/2))
    (ha : a ∈ Icc 0 A) : poly a ≤ X a := by
  have h (n : ℕ) : ∀ c ∈ Icc (0:ℝ) A, poly c ≤ X c + (1/2)^n*c^2 := by
    induction n with
    | zero =>
      intro c hc
      rw [pow_zero, one_mul]
      exact (poly_le_square hc.1 (hc.2.trans hA)).trans (le_add_of_nonneg_left (hp c hc))
    | succ n ih =>
      intro c hc
      have hhalf : c/2 ∈ Icc (0:ℝ) A := ⟨div_nonneg hc.1 (by norm_num), (half_le_self hc.1).trans hc.2⟩
      rw [pow_succ, barrier_identity]
      linarith only [hd c hc, ih (c/2) hhalf]
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one he (show (1/2:ℝ) < 1 by norm_num)
  have hc : a^2 ≤ 1 := by nlinarith only [ha.1, ha.2, hA]
  exact (h n a ha).trans (add_le_add_right
    ((mul_le_of_le_one_right (by positivity) hc).trans hn.le) _)

/-- The inverse cumulative mass x and the first moment X satisfy a one-sided
Lipschitz estimate and the weighted median inequality. -/
theorem moment_barrier (hA : A ≤ 1) (hz : X 0 = 0)
    (hp : ∀ a ∈ Icc 0 A, 0 ≤ X a)
    (hs : ∀ a ∈ Icc 0 A, ∀ b ∈ Icc 0 a,
      (a-b)*(x a - 5*(a-b)) ≤ X a - X b ∧ X a - X b ≤ (a-b)*x a)
    (hd : ∀ a ∈ Icc 0 A, a / 2 ≤ (1-a)*(x a - x (a/2)) + (X a - 2*X (a/2)))
    (ha : a ∈ Icc 0 A) : poly a ≤ X a := by
  apply poly_le hA hp _ ha
  intro c hc
  refine barrier_le (U := fun v => X v - 2 * X (v/2)) hA (by simp [hz]) ?_ hc
  intro v hv
  refine ⟨x v - x (v/2), hd v hv, ?_⟩
  intro w hw
  have hv' : v/2 ∈ Icc (0:ℝ) A := ⟨div_nonneg hv.1 (by norm_num), (half_le_self hv.1).trans hv.2⟩
  have hw' : w/2 ∈ Icc (0:ℝ) (v/2) :=
    ⟨div_nonneg hw.1 (by norm_num), div_le_div_of_nonneg_right hw.2 (by norm_num)⟩
  linarith only [(hs v hv w hw).1, (hs _ hv' _ hw').2]

end Directions.Volterra
