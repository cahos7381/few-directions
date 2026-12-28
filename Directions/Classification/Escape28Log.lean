module

public import Directions.Classification.Escape28Keep
public import Directions.Reduction.FrostFinite

/-!
# A uniform discrete logarithmic truncation estimate for retained observers
-/

@[expose] public section
noncomputable section

open Finset Complex MeasureTheory Filter
open scoped Classical Topology

namespace Directions.BandGap.Escape28

variable {P A : Finset ℂ} {x y : ℂ} {C J j p : ℕ} {ρ : ℝ}

def radiusAt (C j : ℕ) := mesh (Real.exp (-(C:ℝ))) j

def logTail (P : Finset ℂ) (x : ℂ) (C j : ℕ) :=
  ∑ y ∈ P.erase x, Frost.cutoff (radiusAt C j) ‖y-x‖

theorem radiusAt_pos (C j : ℕ) : 0 < radiusAt C j := pow_pos (Real.exp_pos _) _

theorem no_neighbor (hx : x ∈ kept P ρ p J) (hp : 2 ≤ p) (hj : J ≤ j)
    (hn : P.card < 2^j) : others P (mesh ρ j) x = ∅ := by
  have hc := (mem_filter.mp hx).2 j hj
  by_contra he
  have hm := card_pos.mpr (ne_empty_iff_nonempty.mp he)
  have hh : j ≤ peak P.card p j :=
    (Nat.le_mul_of_pos_left j (show 0 < p by omega)).trans (le_max_right _ _)
  exact hn.not_ge ((Nat.pow_le_pow_right (by decide) hh).trans
    ((Nat.le_mul_of_pos_right _ hm).trans hc))

theorem tail_zero (hx : x ∈ kept P (Real.exp (-(C:ℝ))) p J) (hp : 2 ≤ p) (hj : J ≤ j)
    (hn : P.card < 2^j) : logTail P x C j = 0 := by
  apply sum_eq_zero
  intro y hy
  have hr : radiusAt C j ≤ ‖y-x‖ := by
    by_contra! h
    have hm : y ∈ others P (radiusAt C j) x := by
      obtain ⟨hne,hy⟩ := mem_erase.mp hy
      exact mem_erase.mpr ⟨hne,mem_node.mpr ⟨hy,by rw [dist_comm,dist_eq_norm]; exact h.le⟩⟩
    rw [radiusAt,no_neighbor hx hp hj hn] at hm
    exact notMem_empty _ hm
  simp [Frost.cutoff,max_eq_right hr]

theorem tail_step (P : Finset ℂ) (x : ℂ) (C j : ℕ) :
    logTail P x C j ≤ (C:ℝ)*2^j*(others P (radiusAt C j) x).card + logTail P x C (j+1) := by
  have hs : others P (radiusAt C j) x =
      (P.erase x).filter fun y => ‖y-x‖ ≤ radiusAt C j := by
    ext y
    simp only [others,mem_erase,mem_node,mem_filter,dist_comm x y,dist_eq_norm,and_assoc]
  have hh : (C:ℝ)*2^j*(others P (radiusAt C j) x).card =
      ∑ y ∈ P.erase x, if ‖y-x‖ ≤ radiusAt C j then (C:ℝ)*2^j else 0 := by
    rw [hs,← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  rw [logTail,logTail,hh,← sum_add_distrib]
  apply sum_le_sum
  intro y hy
  have hd := norm_pos_iff.mpr (sub_ne_zero.mpr (mem_erase.mp hy).1)
  split
  · rename_i h
    have hl := Real.log_le_log (radiusAt_pos C (j+1))
      (le_max_left (radiusAt C (j+1)) ‖y-x‖)
    have h₁ (k : ℕ) : Real.log (radiusAt C k) = -((C:ℝ)*2^k) := by
      rw [radiusAt,mesh_exp,Real.log_exp]
    rw [Frost.cutoff,Frost.cutoff,max_eq_left h,h₁]
    rw [h₁,pow_succ] at hl
    linarith
  · rename_i h
    rw [Frost.cutoff,max_eq_right (le_of_not_ge h),sub_self,zero_add]
    exact Frost.cutoff_nonneg hd

theorem dyadic_count (hx : x ∈ kept P ρ p J) (hp : 2 ≤ p) (hj : J ≤ j) :
    ((2:ℝ)^j)^2*(others P (mesh ρ j) x).card ≤ (P.card:ℝ) := by
  have hs : j*2 ≤ peak P.card p j := by
    rw [mul_comm]
    exact (Nat.mul_le_mul_right j hp).trans (le_max_right _ _)
  have h := (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) hs)).trans
    ((mem_filter.mp hx).2 j hj)
  rw [← pow_mul]
  exact_mod_cast h

theorem tail_bound_aux (hx : x ∈ kept P (Real.exp (-(C:ℝ))) p J)
    (hp : 2 ≤ p) (m : ℕ) {j : ℕ} (hj : J ≤ j) (hn : P.card < 2^(j+m)) :
    (2:ℝ)^j * logTail P x C j ≤ 2*C*P.card := by
  induction m generalizing j with
  | zero =>
    rw [tail_zero hx hp hj hn,mul_zero]
    positivity
  | succ m ih =>
    have h₁ := ih (j := j+1) (by omega) (by rwa [show j+1+m = j+m.succ by omega])
    rw [pow_succ] at h₁
    have h₂ := mul_le_mul_of_nonneg_left (tail_step P x C j) (show (0:ℝ) ≤ 2^j by positivity)
    have h₃ := mul_le_mul_of_nonneg_left (dyadic_count hx hp hj) (show (0:ℝ) ≤ C by positivity)
    unfold radiusAt at h₂
    linarith only [h₁,h₂,h₃]

theorem log_bound (hx : x ∈ kept P (Real.exp (-(C:ℝ))) p J) (hp : 2 ≤ p) (hj : J ≤ j) :
    (∑ y ∈ P.erase x, Frost.cutoff (radiusAt C j) ‖y-x‖) ≤
      (2*(C:ℝ)/2^j)*P.card := by
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
  exact tail_bound_aux hx hp P.card hj (Nat.lt_two_pow_self.trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _)))

end Directions.BandGap.Escape28
