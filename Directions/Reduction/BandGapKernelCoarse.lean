module

public import Directions.Reduction.BandGapKernelTent

/-!
# No moving shrinking ball has positive limiting mass
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter
open scoped Topology

/-- A coarse-scale estimate at every sample point. -/
def Coarse (P : Finset ℂ) (R ε : ℝ) : Prop :=
  ∀ x ∈ P, (1-ε) * P.card ≤ (P.filter (fun z => R ≤ ‖z-x‖)).card

theorem tent_count {P : Finset ℂ} {p x : ℂ} {n : ℕ} {R ε : ℝ}
    (hp : P.Nonempty) (hs : (n : ℝ) * (‖p-x‖ + R) ≤ 1/2)
    (hb : ((P.filter (fun z => R ≤ ‖z-x‖)).card : ℝ) < (1-ε) * P.card) :
    ε / 2 < (∑ z ∈ P, tent p n z) / P.card := by
  let N := P.filter (fun z => ¬ R ≤ ‖z-x‖)
  have hN : (ε:ℝ) * P.card < N.card := by
    have he : ((P.filter (fun z => R ≤ ‖z-x‖)).card : ℝ) + N.card = P.card := by
      exact_mod_cast card_filter_add_card_filter_not (s := P) (fun z => R ≤ ‖z-x‖)
    linarith
  have hlow : ∑ _ ∈ N, (1:ℝ)/2 ≤ ∑ z ∈ P, tent p n z := by
    refine (sum_le_sum fun z hz => ?_).trans (sum_le_sum_of_subset_of_nonneg
      (show N ⊆ P from filter_subset _ _) (fun z _ _ => (tent_range p n z).1))
    have hz' : ‖z-x‖ < R := lt_of_not_ge (mem_filter.mp hz).2
    have hd := dist_triangle p x z
    rw [dist_comm x z, dist_eq_norm, dist_eq_norm, dist_eq_norm] at hd
    have hd' : ‖p-z‖ ≤ ‖p-x‖ + R := by linarith
    have hl := (mul_le_mul_of_nonneg_left hd' (Nat.cast_nonneg n)).trans hs
    exact le_max_of_le_right (by linarith)
  rw [sum_const, nsmul_eq_mul] at hlow
  rw [lt_div_iff₀ (by exact_mod_cast card_pos.mpr hp : (0:ℝ) < P.card)]
  linarith

variable {μ : Measure ℂ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
variable {P : ℕ → Finset ℂ} {p : ℂ} {x : ℕ → ℂ} {R : ℕ → ℝ} {ε : ℝ}

theorem no_coarse_failure (hl : EmpiricalLimit P μ) (hp : ∀ i, (P i).Nonempty)
    (hx : Tendsto x atTop (𝓝 p)) (hr : Tendsto R atTop (𝓝 0)) (he : 0 < ε)
    (hb : ∀ i, (((P i).filter (fun z => R i ≤ ‖z-x i‖)).card : ℝ) < (1-ε) * (P i).card) :
    False := by
  obtain ⟨n, hn⟩ := ((tent_limit (μ := μ) p).eventually_lt_const
    (show 0 < ε / 2 by positivity)).exists
  have h := (real_empirical_limit hl _ (tent_cont p n)).eventually_lt_const hn
  have hzero : Tendsto (fun i => (n:ℝ) * (‖p-x i‖ + R i)) atTop (𝓝 0) := by
    simpa using (((hx.const_sub p).norm.add hr).const_mul (n:ℝ))
  obtain ⟨i, hi, hi'⟩ := (h.and (hzero.eventually_lt_const (show (0:ℝ) < 1/2 by norm_num))).exists
  exact (tent_count (hp i) hi'.le (hb i)).not_ge hi.le

end BandGap

end Directions
