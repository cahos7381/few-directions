module

public import Directions.Conic.JamisonPaths

/-!
# Positive one-sided gaps in a normalized projection
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Wiring

open scoped Classical
open Grid Corners Views Views.Spread Observers
variable {P A B V X Y : Finset ℂ} {S : Finset ℝ} {x y z t p q a b c d : ℂ}
    {n m k r i j l u v w g b₀ s e N M K : ℕ}

open Sweep
variable {F G H D E : ℕ → ℝ} {α β γ δ u₁ u₂ : ℝ}

/-- Positive gaps on one side of a central gap, after normalization. -/
structure Wing (F : ℕ → ℝ) (c : ℝ) : Prop where
  law : Rec F c 96
  unit : F 0=1
  pos : ∀ i≤96, 0<F i

def reach (F : ℕ → ℝ) (n : ℕ) := ∑ i∈range n,F (i+1)

theorem reach_three (F : ℕ → ℝ) : reach F 3=F 1+F 2+F 3 := by
  norm_num [reach,sum_range_succ]

theorem Wing.mono (h : Wing F α) (hi : i≤j) (hj : j≤96) : reach F i≤reach F j :=
  sum_le_sum_of_subset_of_nonneg (range_mono hi)
    fun _ hn _ => (h.pos _ ((mem_range.mp hn).trans_le hj)).le

theorem Wing.single (h : Wing F α) (hi : 1 ≤ i) (hi' : i≤96) : F i≤reach F 96 := by
  have he : F i=F (i-1+1) := by rw [Nat.sub_add_cancel hi]
  rw [he]
  exact single_le_sum (f:=fun j => F (j+1)) (fun j hj => (h.pos _ (mem_range.mp hj)).le)
    (mem_range.mpr (by omega))

theorem Wing.compare (hf : Wing F α) (hg : Wing G β) (hs : β≤α)
    (hc : F 7≤1) : reach F 3≤reach G 96 := by
  have h := (hf.law.restrict (by decide : 7≤96)).compare
    (hg.law.restrict (by decide : 7≤96)) hs (fun i hi => hf.pos _ (by omega))
    (fun i hi => hg.pos _ (by omega)) (hf.unit.trans hg.unit.symm) (hc.trans_eq hf.unit.symm)
  apply le_trans _ (hg.mono (by decide : 6≤96) le_rfl)
  simpa [reach,sum_range_succ] using h

theorem Wing.grows (h : Wing F α) (ha : 2≤α) (hb : 1≤F 1) (hi : i<96) :
    F i≤F (i+1) := by
  induction i with
  | zero => simpa [h.unit] using h.unit.le.trans hb
  | succ i ih =>
    have hl := ih (by omega)
    have hm := mul_le_mul_of_nonneg_right ha (h.pos (i+1) (by omega)).le
    linarith only [hl,hm,h.law i (by omega)]

theorem Wing.grow_lower (h : Wing F α) (ha : 2≤α) (hb : 1≤F 1) (hi : i≤96) :
    1≤F i := by
  induction i with
  | zero => exact h.unit.ge
  | succ i ih => exact (ih (by omega)).trans (h.grows ha hb (by omega))

theorem Wing.below (h : Wing F α) (h₁ : F 1≤α) (ha : α≤β) (hb : 0≤β) (hi : i<96) :
    F (i+1) ≤ β^(i+1) := by
  induction i with
  | zero => simpa using h₁.trans ha
  | succ i ih =>
    have hv := h.law i (by omega)
    have hs := h.pos i (by omega)
    rw [pow_succ' β (i+1)]
    exact (by linarith only [hv,hs] : F (i+2)≤α*F (i+1)).trans
      (mul_le_mul ha (ih (by omega)) (h.pos _ (by omega)).le hb)

theorem Wing.over (h : Wing F α) (ha : 3≤α) (hb : α≤2*F 1) (hi : i≤96) :
    (α/2)^i ≤ F i := by
  have hp : 1≤F 1 := by linarith
  induction i with
  | zero => simp [h.unit]
  | succ i ih =>
    rw [pow_succ']
    apply le_trans (mul_le_mul_of_nonneg_left (ih (by omega)) (by linarith : 0≤α/2))
    cases i with
    | zero => rw [h.unit];linarith
    | succ i =>
      have ht := h.grows (by linarith) hp (by omega : i<96)
      have hv := h.law i (by omega)
      have hg := mul_le_mul_of_nonneg_right ha (h.pos (i+1) (by omega)).le
      linarith only [ht,hv,hg,h.pos (i+1) (by omega)]

theorem Wing.large_reach (h : Wing F α) (ha : 3≤α) (hb : α≤2*F 1) :
    6*α^10 ≤ reach F 96 := by
  apply le_trans _ (h.single (by decide : 1≤40) (by decide))
  apply le_trans _ (h.over ha hb (by decide))
  have he : 6*(2:ℝ)^10 ≤ (α/2)^30 :=
    le_trans (by norm_num : 6*(2:ℝ)^10 ≤ (3/2)^30)
      (pow_le_pow_left₀ (by norm_num) (by linarith) 30)
  rw [show (40:ℕ)=30+10 by rfl,pow_add]
  apply le_trans _ (mul_le_mul_of_nonneg_right he (pow_nonneg (by linarith : 0≤α/2) 10))
  exact le_of_eq (by ring)

theorem Wing.reach_floor (h : Wing F α) (hb : α≤2*F 1) : 39≤reach F 96 := by
  rcases le_or_gt α 2 with ha|ha
  · have hr : Rec (fun _ => (1:ℝ)) 2 96 := by intro i hi;norm_num
    have hl (j) (hj : j∈range 95) :
        (1:ℝ) ≤ F (j+1) + F (95-1-j+1) := by
      have hi := mem_range.mp hj
      rw [show 95-1-j+1=96-(j+1) by omega]
      exact hr.barrier (h.law.plus h.law.turn) ha (fun _ _ => one_pos)
        (fun i hi => add_pos (h.pos _ hi) (h.pos _ (by omega)))
        (by norm_num [h.unit];exact (h.pos _ le_rfl).le)
        (by norm_num [h.unit];exact (h.pos _ le_rfl).le) (by omega : j+1≤96)
    have hh := sum_le_sum hl
    rw [sum_const,card_range,sum_add_distrib,sum_range_reflect (fun i => F (i+1)) 95] at hh
    have ht := h.mono (by decide : 95≤96) le_rfl
    norm_num at hh
    unfold reach at *
    linarith
  have h₁ : 1≤F 1 := by linarith
  have hh := sum_le_sum (s:=range 96) fun i hi => h.grow_lower ha.le h₁ (mem_range.mp hi)
  rw [sum_const,card_range] at hh
  exact le_trans (by norm_num) hh

theorem Wing.short_reach (h : Wing F α) (ha : α≤3) (hb : F 1≤α) : reach F 3 ≤ 39 := by
  rw [reach_three]
  have he (i) (hi : i<96) := h.below hb ha (by norm_num) hi
  have h₀ := he 0 (by decide)
  have h₁ := he 1 (by decide)
  have h₂ := he 2 (by decide)
  norm_num at h₀ h₁ h₂
  linarith

end Wiring

end Directions
