module

public import Addenda.Asymptotics.Power28Limit
public import Directions.Margin.Sift27Basic

/-!
# All-scale bounds on disks centered at retained sample points
-/

@[expose] public section
noncomputable section

open Finset Complex
open scoped Classical

namespace Directions.BandGap.Escape28.Power28

open Filter
open scoped Topology

variable {P W : Finset ℂ} {ρ s r α : ℝ} {A D J L p : ℕ} {x : ℂ}

def Clean (P W : Finset ℂ) (α : ℝ) : Prop :=
  ∀ x ∈ W, ∀ r : ℝ, 0 ≤ r → ((others P r x).card : ℝ) ≤ 4*P.card*r^α

theorem half_exp (hs : 0 < s) (hu : s < 1) :
    ∃ α : ℝ, 0 < α ∧ s^α = (2:ℝ)⁻¹ := by
  have hn := Real.log_neg hs hu
  refine ⟨Real.log (2:ℝ)⁻¹ / Real.log s,
    div_pos_of_neg_of_neg (Real.log_neg (by norm_num) (by norm_num)) hn,?_⟩
  rw [Real.rpow_def_of_pos hs,mul_div_cancel₀ _ hn.ne,Real.exp_log (by norm_num)]

theorem gap (hs : 0 < s) (hu : s < 1) (hr : 0 < r) (hr' : r ≤ s) :
    ∃ j : ℕ, s^(j+2) < r ∧ r ≤ s^(j+1) := by
  have he : ∃ j : ℕ, s^(j+1) < r := by
    obtain ⟨k,hk⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hs.le hu).eventually_lt_const hr).exists
    exact ⟨k,(pow_le_pow_of_le_one hs.le hu.le (Nat.le_succ k)).trans_lt hk⟩
  have hh := Nat.find_spec he
  have hp : Nat.find he ≠ 0 := by
    intro hz
    rw [hz,zero_add,pow_one] at hh
    exact hh.not_ge hr'
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hp
  rw [hj] at hh
  exact ⟨j,hh,le_of_not_gt (Nat.find_min he (show j < Nat.find he by omega))⟩

theorem real_scale (hs : 0 < s) (hα : 0 < α) (he : s^α = (2:ℝ)⁻¹)
    (j : ℕ) (hr : s^(j+2) < r) :
    ((2:ℝ)^j)⁻¹ ≤ 4*r^α := by
  have hh := Real.rpow_le_rpow (by positivity) hr.le hα.le
  rw [← Real.rpow_natCast_mul hs.le,mul_comm,Real.rpow_mul_natCast hs.le,he,inv_pow,
    pow_add] at hh
  rw [mul_inv_rev] at hh
  norm_num at hh
  linarith

theorem empty_others {u : ℝ} (h : x ∈ P) (hx : x ∉ closeSet P u) (hr : r ≤ u) :
    others P r x = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro y hy
  obtain ⟨hne,hy⟩ := mem_erase.mp hy
  obtain ⟨hy,hd⟩ := mem_node.mp hy
  rw [dist_comm,dist_eq_norm] at hd
  exact hx (mem_filter.mpr ⟨h,y,hy,hne.symm,hd.trans hr⟩)

theorem retained (hp : 0 < ρ) (hu : ρ < 1)
    (hA : 0 < A) (hD : loadCost A L ≤ D)
    (hα : 0 < α) (he : (ρ^D)^α = (2:ℝ)⁻¹) (P : Finset ℂ) (p : ℕ) :
    Clean P (kept P ρ p L \ closeSet P (radius ρ A P.card)) α := by
  intro x hx r hr
  obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
  rcases le_or_gt r (radius ρ A P.card) with h|h
  · rw [empty_others (mem_filter.mp hx).1 hx' h,card_empty,Nat.cast_zero]
    positivity
  have hs : 0 < ρ^D := pow_pos hp _
  have hr' : 0 < r := (pow_pos hp _).trans h
  rcases le_or_gt r (ρ^D) with hs'|hs'
  · have hD' : 0 < D := lt_of_lt_of_le (by unfold loadCost; positivity) hD
    have hl : ρ^D < 1 := pow_lt_one₀ hp.le hu hD'.ne'
    obtain ⟨j,hj,hj'⟩ := gap hs hl hr' hs'
    have hcard := kept_count hp hu hA hD (h.trans_le hj') hx
    have hc : 2^j * (others P r x).card ≤ P.card := by
      apply le_trans _ hcard
      exact Nat.mul_le_mul (Nat.le_self_pow (by decide : 16 ≠ 0) _)
        (card_le_card (erase_subset_erase x (node_mono P x hj')))
    have hm : (2:ℝ)^j*(others P r x).card ≤ P.card := by exact_mod_cast hc
    have hh := (le_inv_mul_iff₀ (by positivity : (0:ℝ) < 2^j)).mpr hm
    exact hh.trans ((mul_le_mul_of_nonneg_right (real_scale hs hα he j hj)
      (by positivity : 0 ≤ (P.card:ℝ))).trans_eq (by ring))
  have hc : ((others P r x).card:ℝ) ≤ P.card :=
    Nat.cast_le.mpr (card_le_card ((erase_subset _ _).trans (filter_subset _ _)))
  have hh := Real.rpow_le_rpow hs.le hs'.le hα.le
  rw [he] at hh
  linarith [mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (P.card:ℝ)),
    show 0 ≤ (P.card:ℝ) by positivity]

end Directions.BandGap.Escape28.Power28

