/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Torus.ExpandParseval

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

variable {T : Finset Point} {p : Point} {S : Finset Chart} {U : Finset ℂ}
variable {d k n m : ℕ} {q : Fin d → ℂ}

namespace Expand
open Real
variable {A B : Finset ℂ} {H : AddSubgroup ℂ} {r e : ℕ}
variable {ι : Type*} {v : ι → ℂ} {x t u : ℂ}

section Scalar

/-- A finite polynomial sum normalized by the next power of z. -/
def residue (P : ℕ → ℂ) (z : ℂ) (m : ℕ) : ℂ :=
  (∑ i ∈ range m, z^i*P i) / z^m

theorem residue_next {P : ℕ → ℂ} {z : ℂ} (hz : z ≠ 0) (m : ℕ) :
    residue P z (m+1) = (residue P z m + P m)/z := by
  unfold residue
  rw [sum_range_succ,pow_succ]
  field_simp

theorem residue_bound {P : ℕ → ℂ} {z : ℂ} (hz : 9 ≤ ‖z‖) (m : ℕ) :
    81 * ‖residue P z (m+1)‖^2 ≤ 2*(‖residue P z m‖^2 + ‖P m‖^2) := by
  have hz₀ : z ≠ 0 := by intro h; norm_num [h] at hz
  rw [residue_next hz₀,norm_div,div_pow,←mul_div_assoc]
  calc
    _ ≤ ‖residue P z m + P m‖^2 := by
      rw [div_le_iff₀ (by positivity)]
      have h : (81:ℝ) ≤ ‖z‖^2 := by nlinarith
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ ≤ (‖residue P z m‖ + ‖P m‖)^2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) _
    _ ≤ _ := by nlinarith [sq_nonneg (‖residue P z m‖ - ‖P m‖)]

theorem residue_last {P : ℕ → ℂ} {z : ℂ} (hz : z ≠ 0) (hm : m < n)
    (h : (∑ i ∈ range n, z^i*P i) = 0) (hh : ∀ i, m < i → i < n → P i = 0) :
    P m = -residue P z m := by
  have hu : (∑ i ∈ range (m+1), z^i*P i) = 0 := by
    refine (sum_subset (range_mono hm) ?_).trans h
    intro i hi hi'
    rw [hh i (by simp only [mem_range] at hi'; omega) (mem_range.mp hi),mul_zero]
  have hv : residue P z (m+1) = 0 := by rw [residue, hu, zero_div]
  rw [residue_next hz] at hv
  exact eq_neg_of_add_eq_zero_right ((div_eq_zero_iff.mp hv).resolve_right hz)

end Scalar

/-- The squared mean of each normalized partial sum is at most 1/32 of the
common squared-mean bound on the original coefficients. -/
theorem sum_residue [Fintype ι] {P : ι → ℕ → ℂ} {z : ι → ℂ} {M : ℝ}
    (hz : ∀ b, 9 ≤ ‖z b‖) (hs : 0 ≤ M)
    (h : ∀ j, j < n → (∑ b, ‖P b j‖^2) ≤ M) (m : ℕ) (hm : m ≤ n) :
    32*(∑ b, ‖residue (P b) (z b) m‖^2) ≤ M := by
  induction m with
  | zero => simpa [residue] using hs
  | succ m ih =>
    have hh := sum_le_sum (s:=univ) (fun b _ =>
      residue_bound (P:=P b) (hz b) m)
    rw [←mul_sum,←mul_sum,sum_add_distrib] at hh
    linarith only [hh, h m hm, ih (by omega),hs]

theorem highest [Fintype ι] {P : ι → ℕ → ℂ} {z : ι → ℂ} {M : ℝ}
    (hz : ∀ b, 9 ≤ ‖z b‖) (hs : 0 ≤ M)
    (h : ∀ j, j < n → (∑ b, ‖P b j‖^2) ≤ M)
    (hzero : ∀ b, (∑ i ∈ range n, (z b)^i*P b i) = 0)
    (hm : m < n) (hh : ∀ b i, m < i → i < n → P b i = 0) :
    32*(∑ b, ‖P b m‖^2) ≤ M := by
  refine le_trans (le_of_eq ?_) (sum_residue hz hs h m hm.le)
  congr 1
  refine sum_congr rfl (fun b _ => ?_)
  have hn : z b ≠ 0 := by intro hu; have := hz b; norm_num [hu] at this
  rw [residue_last hn hm (hzero b) (hh b),norm_neg]

end Expand

end ComplexGap


end Directions.Critical
