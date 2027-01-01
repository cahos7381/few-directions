/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Spokes.CentrexCircle

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace SpokeTriple

variable (Q : SpokeTriple) {v : ℝ}

theorem mid_left_value (hb : Q.B = {1}) (hv : v ∈ Q.A) (h : Q.r < Q.T*v) :
    (Q.T*v-Q.r)/Q.a ∈ Q.A := by
  have hd : code ((Q.T*v) • Q.x + (1:ℝ) • Q.z) ∈ Q.D := by
    simpa only [smul_smul] using (Q.cross v hv _ Q.right).2
  obtain ⟨α,hα,b,hm,he⟩ := Q.sum_left zero_lt_one hd (by rwa [one_mul])
  rw [hb,mem_singleton] at hm
  rw [div_one,hm,div_one] at he
  rwa [he]

theorem mid_left_large (ht : 1 < Q.T) (hb : Q.B = {1}) (hA : 1 < Q.A.card) :
    Q.r = Q.T ∧ Q.a = Q.T^2-1 := by
  have bad (ha : Q.a = Q.T - Q.r) : False := by
    obtain ⟨v,hv,hgt,_⟩ := second_of_two Q.left Q.lower hA
    let u := Q.A.max' ⟨v,hv⟩
    have hu : u ∈ Q.A := max'_mem _ _
    have hgu : 1 < u := hgt.trans_le (le_max' _ _ hv)
    have hl := Q.pa
    have hr : Q.r < Q.T*u := by
      have := lt_mul_of_one_lt_right Q.s0 hgu
      linarith
    have he : (Q.T*u-Q.r)/Q.a ≤ u := le_max' _ _ (Q.mid_left_value hb hu hr)
    rw [div_le_iff₀ Q.pa,ha] at he
    have := lt_mul_of_one_lt_right Q.pr hgu
    linarith
  rcases Q.asymmetric ht with ⟨hr,ha⟩|⟨hr,ha⟩|h
  · exact (bad (by rw [ha,hr])).elim
  · exact (bad (by rw [ha,hr])).elim
  exact h

theorem mid_right_single (ht : 1 < Q.T) (hb : Q.B = {1}) (hA : 1 < Q.A.card) :
    Q.F.card = 1 := by
  have hc := card_pos.mpr (show Q.F.Nonempty from ⟨1,Q.right⟩)
  by_contra! hne
  have he := (Q.mid_left_large ht hb hA).1
  have hh : Q.r⁻¹ = Q.T := (Q.rev.mid_left_large ht hb (show 1 < Q.F.card by omega)).1
  rw [he] at hh
  have := inv_lt_one_of_one_lt₀ ht
  linarith

theorem mid_left_lower (ht : 1 < Q.T) (hb : Q.B = {1}) (hA : 1 < Q.A.card)
    (hv : v ∈ Q.A) (h : 1 < v) : Q.T^2 ≤ v := by
  obtain ⟨hr,ha⟩ := Q.mid_left_large ht hb hA
  have hd : code (v • Q.x + Q.T • Q.z) ∈ Q.D := by
    simpa only [one_smul] using (Q.cross _ hv _ Q.right).1
  by_contra! he
  have h₁ : v < Q.T * Q.r := by rwa [hr,←sq]
  have h₂ := Q.sum_right_bound (zero_lt_one.trans h) hd h₁
  rw [hr,ha,←sq] at h₂
  have := div_lt_self (pow_pos Q.s0 2) h
  linarith

theorem mid_left_step (ht : 1 < Q.T) (hb : Q.B = {1}) (hA : 1 < Q.A.card)
    (hv : v ∈ Q.A) (h : 1 < v) :
    (Q.T*v-Q.T)/Q.a ∈ Q.A ∧ 1 < (Q.T*v-Q.T)/Q.a := by
  obtain ⟨hr,ha⟩ := Q.mid_left_large ht hb hA
  have hl := Q.mid_left_lower ht hb hA hv h
  have he := Q.mid_left_value hb hv (by rw [hr]; exact lt_mul_of_one_lt_right Q.s0 h)
  rw [hr] at he
  refine ⟨he,ht.trans_le ((le_div_iff₀ Q.pa).mpr ?_)⟩
  rw [ha]
  nlinarith only [mul_le_mul_of_nonneg_left hl Q.s0.le]

theorem mid_left_unique (ht : 1 < Q.T) (hb : Q.B = {1}) (hA : 1 < Q.A.card) :
    ∃ v ∈ Q.A, 1 < v ∧ (∀ u ∈ Q.A, 1 < u → u=v) ∧ Q.T*v-Q.T = v*Q.a := by
  obtain ⟨v,hv,hgt,hvmin⟩ := second_of_two Q.left Q.lower hA
  obtain ⟨hf,hfgt⟩ := Q.mid_left_step ht hb hA hv hgt
  have h₁ := hvmin _ hf hfgt
  rw [le_div_iff₀ Q.pa] at h₁
  have h₂ : Q.a < Q.T := by
    by_contra! hh
    have := mul_le_mul_of_nonneg_left hh (zero_lt_one.trans hgt).le
    linarith
  let u := Q.A.max' ⟨v,hv⟩
  have hu : u ∈ Q.A := max'_mem _ _
  have hvu : v ≤ u := le_max' _ _ hv
  have h₃ : (Q.T*u-Q.T)/Q.a ≤ u :=
    le_max' _ _ (Q.mid_left_step ht hb hA hu (hgt.trans_le hvu)).1
  rw [div_le_iff₀ Q.pa] at h₃
  have he : v = u := by
    by_contra! hn
    have := mul_pos (sub_pos.mpr h₂) (sub_pos.mpr (hvu.lt_of_ne hn))
    linarith
  rw [← he] at h₃
  refine ⟨v,hv,hgt,?_,le_antisymm h₃ h₁⟩
  intro w hw hw'
  exact le_antisymm ((le_max' _ _ hw).trans_eq he.symm) (hvmin _ hw hw')

theorem mid_left_finish (ht : 1 < Q.T) (hb : Q.B = {1}) (hA : 1 < Q.A.card) :
    Q.T^2 = 2 ∧ Q.A.card = 2 := by
  obtain ⟨v,hv,hgt,hvmin,hvfix⟩ := Q.mid_left_unique ht hb hA
  obtain ⟨hr,ha⟩ := Q.mid_left_large ht hb hA
  have hl := Q.mid_left_lower ht hb hA hv hgt
  have hg : 0 < Q.T^2 - 1 := ha ▸ Q.pa
  have hv' : Q.T^2 < v := by
    apply hl.lt_of_ne
    intro h
    rw [←h,ha] at hvfix
    have := mul_pos (sub_pos.mpr ht) (mul_pos Q.s0 hg)
    linarith
  have hd : code (v • Q.x + Q.T • Q.z) ∈ Q.D := by
    simpa only [one_smul] using (Q.cross _ hv _ Q.right).1
  obtain ⟨α,hα,b,hm,he⟩ := Q.sum_left Q.s0 hd (by rwa [hr,←sq])
  rw [hb,mem_singleton] at hm
  rw [hm,div_one,hr] at he
  have hlt : α < v := by
    rw [←he,div_lt_iff₀ Q.pa]
    have h₁ := div_lt_self (zero_lt_one.trans hgt) ht
    have h₂ := lt_mul_of_one_lt_left (zero_lt_one.trans hgt) ht
    linarith
  have he' : α = 1 := by
    by_contra! hn
    exact hlt.ne (hvmin _ hα ((Q.lower _ hα).lt_of_ne (Ne.symm hn)))
  rw [he',div_eq_iff Q.pa.ne',one_mul,sub_eq_iff_eq_add,div_eq_iff Q.s0.ne',ha] at he
  rw [he,ha] at hvfix
  constructor
  · apply sub_eq_zero.mp
    apply mul_left_cancel₀ (mul_pos Q.s0 hg).ne'
    rw [mul_zero]
    linear_combination -hvfix
  · have heq : Q.A ⊆ {1,v} := by
      intro a ha'
      rw [mem_insert,mem_singleton]
      exact ((Q.lower _ ha').eq_or_lt).imp Eq.symm (hvmin _ ha')
    have hu := (card_le_card heq).trans (card_le_two ..)
    omega

end SpokeTriple

end Directions.Critical
