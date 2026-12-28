module

public import Directions.Classification.Escape28Log
public import Directions.Reduction.FrostCounts

/-!
# Distorted logarithmic kernels for arbitrary subsets of the original cloud
-/

@[expose] public section
noncomputable section

open Finset Complex MeasureTheory Filter
open scoped Classical Topology

namespace Directions.BandGap.Escape28

variable {P A : Finset ℂ} {x y z : ℂ} {C J j p : ℕ} {ρ D r R u v ε : ℝ} {d : ℂ → ℝ}

theorem distorted_bound (hz : z ∈ kept P (Real.exp (-(C:ℝ))) p J)
    (hp : 2 ≤ p) (hj : J ≤ j) (ha : A ⊆ P)
    (hD : 0 < D) (hd : ∀ x : ℂ, ‖x-z‖ ≤ D*d x) (hr : 0 < r) (hs : D*r ≤ radiusAt C j) :
    (∑ y ∈ A.erase z, Frost.cutoff r (d y)) ≤ (2*(C:ℝ)/2^j)*P.card := by
  apply le_trans _ (log_bound hz hp hj)
  apply le_trans (b := ∑ y ∈ A.erase z, Frost.cutoff (radiusAt C j) ‖y-z‖)
  · exact sum_le_sum fun y hy => Frost.compare_cutoff hr (radiusAt_pos C j) hD
      (norm_pos_iff.mpr (sub_ne_zero.mpr (mem_erase.mp hy).1)) (hd y) hs
  exact sum_le_sum_of_subset_of_nonneg (erase_subset_erase _ ha)
    fun _ hy _ => Frost.cutoff_nonneg (norm_pos_iff.mpr (sub_ne_zero.mpr (mem_erase.mp hy).1))

theorem tiny (C J : ℕ) (he : 0 < ε) :
    ∃ j ≥ J, 2*(C:ℝ)/2^j ≤ ε := by
  obtain ⟨n,hn⟩ := exists_nat_gt (2*(C:ℝ)/ε)
  refine ⟨n+J,Nat.le_add_left _ _,?_⟩
  have hh : n ≤ 2^(n+J) := (Nat.le_add_right _ _).trans Nat.lt_two_pow_self.le
  have h' : 2*(C:ℝ)/ε ≤ (2:ℝ)^(n+J) := hn.le.trans (by exact_mod_cast hh)
  rw [div_le_iff₀ (by positivity)]
  rw [div_le_iff₀ he] at h'
  linarith

variable {S G : ℕ → Finset ℂ}

/-- A row-uniform modulus for every distorted distance, with all source points
still available and only the set of observers restricted. -/
def LogTight (S G : ℕ → Finset ℂ) : Prop :=
  ∀ D : ℝ, 0 < D → ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ ∀ i,
    ∀ z ∈ G i, ∀ A ⊆ S i, ∀ d : ℂ → ℝ, (∀ x, ‖x-z‖ ≤ D*d x) →
      ∀ r : ℝ, 0 < r → r ≤ R →
        (∑ y ∈ A.erase z, Frost.cutoff r (d y)) ≤ ε*(S i).card

theorem kept_tight (S : ℕ → Finset ℂ) (C J : ℕ) (hp : 2 ≤ p) :
    LogTight S (fun i => kept (S i) (Real.exp (-(C:ℝ))) p J) := by
  intro D hD ε he
  obtain ⟨j,hj,hh⟩ := tiny C J he
  refine ⟨radiusAt C j / D,div_pos (radiusAt_pos _ _) hD,?_⟩
  intro i z hz A ha d hd r hr hR
  rw [le_div_iff₀ hD,mul_comm] at hR
  exact (distorted_bound hz hp hj ha hD hd hr hR).trans (mul_le_mul_of_nonneg_right hh (by positivity))

end Directions.BandGap.Escape28
