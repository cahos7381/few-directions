/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Radial.RadialSum

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace Radial

/-! The middle row can meet an outer row in an orbit only for the
three by three grid, among the reduced row parameters. -/

open FamilyKey Complex

variable {r m n i j : ℕ} {a : ℝ}

theorem sweep_gap (hi : i<r) (ha : 0<a) (hb : a≤1)
    (he : (r:ℝ)*a^4 = a^4 + sweep r i) : r ≤ 3 ∧ (2 ≤ r → a=1) := by
  have hh (j : ℕ) (hj : j≠i) : 1 ≤ |(i:ℝ)-j| := by
    rcases Nat.lt_or_gt_of_ne hj with h|h
    · have h₁ : (j:ℝ)+1 ≤ i := by exact_mod_cast h
      exact le_trans (by linarith : 1≤(i:ℝ)-j) (le_abs_self _)
    have h₁ : (i:ℝ)+1 ≤ j := by exact_mod_cast h
    exact le_trans (by linarith : 1 ≤ -((i:ℝ)-j)) (neg_le_abs _)
  let f (j : ℕ) := (if j=i then a^4 else 0) + ((i:ℝ)-j)^4
  have hle (j : ℕ) (_hj : j ∈ range r) : a^4 ≤ f j := by
    by_cases h : j=i
    · simp [f,h]
    simp only [f,ite_eq_right h,zero_add]
    rw [←(show Even 4 by decide).pow_abs ((i:ℝ)-j)]
    exact pow_le_pow_left₀ ha.le (hb.trans (hh _ h)) _
  have hs : (∑ _j ∈ range r, a^4) = ∑ j ∈ range r, f j := by
    unfold f
    rw [sum_add_distrib,sum_ite_eq',ite_eq_left (mem_range.mpr hi),sum_const,card_range,
      nsmul_eq_mul]
    exact he
  have hu (j : ℕ) (hj : j<r) (hn : j ≠ i) : a = |(i:ℝ)-j| := by
    have e := (sum_eq_sum_iff_of_le hle).mp hs j (mem_range.mpr hj)
    simp only [f,ite_eq_right hn,zero_add] at e
    exact (pow_left_inj₀ ha.le (abs_nonneg _) (by decide : 4 ≠ 0)).mp
      (e.trans ((show Even 4 by decide).pow_abs _).symm)
  have hb' (j : ℕ) (hj : j<r) : i ≤ j+1 ∧ j ≤ i+1 := by
    by_cases h : j=i
    · omega
    have h' := abs_le.mp ((hu j hj h).symm.le.trans hb)
    have h₁ : (i:ℝ) ≤ j+1 := by linarith
    have h₂ : (j:ℝ) ≤ i+1 := by linarith
    exact ⟨by exact_mod_cast h₁,by exact_mod_cast h₂⟩
  have := hb' 0 (by omega)
  have := hb' (r-1) (by omega)
  refine ⟨by omega,fun hr => le_antisymm hb ?_⟩
  obtain ⟨j,hj,hn⟩ : ∃ j<r, j ≠ i := by
    by_cases h : i=0
    · exact ⟨1,by omega,by omega⟩
    exact ⟨0,by omega,Ne.symm h⟩
  rw [hu j hj hn]
  exact hh j hn

theorem middle_single (ha : a ∈ halves m n)
    (he : Agree (rowModel r m n) 0 (a • (1:ℂ)) (spoke (i:ℝ))) : halves m n = {a} := by
  have hp := Pos.halves _ _ _ ha
  ext t
  rw [mem_singleton]
  refine ⟨fun ht => ?_,fun h => h.symm ▸ ha⟩
  have h₁ := Pos.halves _ _ _ ht
  have h₂ := div_pos h₁ hp
  have hz := (he.scale (t/a)).mp (by
    rw [smul_smul,div_mul_cancel₀ _ hp.ne']
    exact arm_mem _ ht)
  have h := (outside hz (by simpa [spoke] using h₂.ne')).1
  simpa [spoke,abs_of_pos h₂,div_eq_one_iff_eq hp.ne'] using h

theorem middle_outer (hr : 2≤r) (hb : 3≤r ∨ 2≤m+n) (hi : i<r)
    (ha : a ∈ halves m n)
    (he : Agree (rowModel r m n) 0 (a • (1:ℂ)) (spoke (i:ℝ))) : r=3 ∧ m=1 ∧ n=0 := by
  have hsing := middle_single ha he
  have hc := halves_card m n
  rw [hsing,card_singleton] at hc
  have hp := Pos.halves _ _ _ ha
  have hval : (m=1 ∧ n=0 ∧ a=1) ∨ (m=0 ∧ n=1 ∧ a=1/2) := by
    have ha' : (m=1 ∧ n=0) ∨ (m=0 ∧ n=1) := by omega
    rcases ha' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Or.inl ⟨rfl,rfl,by simpa [halves] using ha⟩
    exact Or.inr ⟨rfl,rfl,by simpa [halves] using ha⟩
  have hu : a ≤ 1 := by rcases hval with h|h <;> norm_num [h.2.2]
  have hh := he.2
  rw [inner_area,outer_area,hsing,sum_singleton] at hh
  have hs := sweep_gap hi hp hu (mul_left_cancel₀ (by norm_num : (2:ℝ)≠0) hh)
  rcases hval with h|h
  · exact ⟨by omega,h.1,h.2.1⟩
  linarith [hs.2 hr,h.2.2]

end Radial

end Directions.Critical
