/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Labels.LabelFibres

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Label

open Fibres Real
variable {A B : Finset ℂ} {H J : AddSubgroup ℂ} {x y t a b : ℂ} {e m n d r : ℕ}

theorem deficit (ha : (A \ B).card ≤ n) (ht : t≠0) (hs : (ends B t).card ≤ m)
    {ρ : ℝ} (hρ : 0≤ρ) :
    (∑ x∈A, max (ρ-log (size A (line t) x)) 0) ≤ exp ρ * m + ρ*n := by
  have hh := end_count (A:=A) (S:=A∩B) inter_subset_left inter_subset_right (own t) ht
  rw [←sum_sdiff (show A∩B ⊆ A from inter_subset_left),add_comm]
  apply add_le_add
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (hh.trans (Nat.cast_le.mpr hs)) (exp_pos ρ).le)
    rw [Finset.mul_sum]
    refine sum_le_sum fun x hx => ?_
    have hp := size_pos (line t) (mem_inter.mp hx).1
    rw [←mul_div_assoc,mul_one]
    apply max_le _ (by positivity)
    have h := log_le_sub_one_of_pos (div_pos (exp_pos ρ) hp)
    rw [log_div (by positivity) hp.ne',log_exp] at h
    linarith only [h]
  rw [mul_comm ρ]
  have h' : A \ (A∩B)=A \ B := by ext; simp
  rw [h']
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ha) hρ)
  rw [←nsmul_eq_mul,←sum_const]
  exact sum_le_sum fun _ hx => max_le
    (sub_le_self _ (log_nonneg (size_one _ (mem_sdiff.mp hx).1))) hρ

theorem action_deficit (hh : Action A n a) (ht : t≠0) (hs : Step A m t)
    {ρ : ℝ} (hρ : 0≤ρ) :
    (∑ x∈A, max (ρ-log (size A (line (a*t)) x)) 0) ≤ exp ρ * m + ρ*n := by
  obtain ⟨b,ha,hf⟩ := hh
  let f := fun x => a*x+b
  apply deficit (B:=A.image f) _ (mul_ne_zero ha ht) _ hρ
  · have h := card_inter_add_card_sdiff A (A.image f)
    have g := card_inter_add_card_sdiff (A.image f) A
    rw [inter_comm,card_image_of_injective _ hf.1] at g
    have hu : (A.image f \ A).card ≤ n := hf.2
    omega
  rw [translate_image A t (a*t) hf.1 (by intro x;ring)]
  exact hs.2


end Label

end ComplexGap

end Directions.Critical
