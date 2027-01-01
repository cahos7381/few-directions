/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Angular.SquareInput

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Polar

open Real

/-!
# Finite sums over complete dyadic cells
-/

variable {M b d w u v i j z x y l k L K B t r s : ℕ} {G E : Finset ℕ}
  {f g : ℕ → ℝ} {p : ℕ → ℕ → ℝ}


theorem cell_iff (hw : 0 < w) : x ∈ bar (i*w) w ↔ x/w = i := by
  rw [mem_bar]
  constructor
  · rintro ⟨hl,hr⟩
    exact Nat.div_eq_of_lt_le hl (by rwa [add_mul,one_mul])
  intro h
  subst i
  rw [mul_comm]
  have h' := Nat.lt_mul_div_succ x hw
  rw [mul_add,mul_one] at h'
  exact ⟨Nat.mul_div_le x w,h'⟩

theorem cell_bounds (x : ℕ) (hw : 0 < w) :
    (x/w)*w ≤ x ∧ x < (x/w+1)*w := by
  rw [add_mul,one_mul]
  exact mem_bar.mp ((cell_iff hw).mpr rfl)

theorem cell_subrange (hi : i ∈ slots M 1 w) : bar (i*w) w ⊆ range M := by
  intro x hx
  exact in_slots hi (by simpa using hx)

theorem sum_cells_le (M : ℕ) (hw : 0 < w) (g : ℕ → ℝ)
    (hg : ∀ i ∈ range M, 0 ≤ g i) :
    (∑ i ∈ slots M 1 w, ∑ x ∈ bar (i*w) w, g x) ≤ ∑ x ∈ range M, g x := by
  simpa [deck] using deck_sum M 1 hw g hg

theorem le_sum_cells (M : ℕ) (hw : 0 < w) (g : ℕ → ℝ)
    (hg : ∀ i ∈ range M, 0 ≤ g i)
    (hz : ∀ x ∈ range M, M < (x/w+1)*w → g x = 0) :
    (∑ x ∈ range M, g x) ≤ ∑ i ∈ slots M 1 w, ∑ x ∈ bar (i*w) w, g x := by
  let h := fun i x => if x ∈ bar (i*w) w then g x else 0
  have eq (i : ℕ) (hi : i ∈ slots M 1 w) :
      (∑ x ∈ bar (i*w) w, g x) = ∑ x ∈ range M, h i x := by
    unfold h
    rw [←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (cell_subrange hi)]
  rw [sum_congr rfl eq,sum_comm]
  apply sum_le_sum
  intro x hx
  have hh (i : ℕ) (_ : i ∈ slots M 1 w) : 0 ≤ h i x := by
    unfold h
    split
    · exact hg x hx
    exact le_rfl
  by_cases hi : (x/w+1)*w ≤ M
  · have hle := single_le_sum hh ((slots_iff hw).mpr hi)
    simpa only [h,ite_eq_left ((cell_iff hw).mpr rfl)] using hle
  rw [hz x hx (by omega)]
  exact sum_nonneg hh

def pointFee (M v : ℕ) (p : ℕ → ℕ → ℝ) (x : ℕ) : ℝ :=
  if (x/v+1)*v ≤ M then p (x/v) v else 0

theorem pointFee_nonneg (hp : ∀ i v, 0 ≤ p i v) (M v x : ℕ) : 0 ≤ pointFee M v p x := by
  unfold pointFee
  split
  · exact hp _ _
  exact le_rfl

theorem fee_nonneg (hp : ∀ i v, 0 ≤ p i v) (M b r : ℕ) : 0 ≤ fee M b p r :=
  sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (hp _ _)

theorem pointFee_sum (hp : ∀ i v, 0 ≤ p i v) (M : ℕ) (hb : 0 < b) (r : ℕ) :
    (∑ x ∈ range M, pointFee M (2^r*b) p x) ≤ fee M b p r := by
  let v := 2^r*b
  have hv : 0 < v := by unfold v; positivity
  refine (le_sum_cells M hv _ (fun x _ => pointFee_nonneg hp M v x)
    (fun x _ h => by rw [pointFee,ite_eq_right h.not_ge])).trans ?_
  apply sum_le_sum
  intro i hi
  have he (x : ℕ) (hx : x ∈ bar (i*v) v) : pointFee M v p x = p i v := by
    rw [pointFee,(cell_iff hv).mp hx,ite_eq_left ((slots_iff hv).mp hi)]
  rw [sum_congr rfl he,sum_const,bar_size,nsmul_eq_mul]

def inside (M v i : ℕ) := 4 ≤ i ∧ (i+5)*v ≤ M

def forward (M v : ℕ) (g : ℕ → ℝ) (x : ℕ) : ℝ :=
  if inside M v (x/v) then ∑ y ∈ bar ((x/v-4)*v) (9*v), g y else 0

theorem inside_slots (hi : inside M v i) (hv : 0 < v) :
    i-4 ∈ slots M 9 v := by
  obtain ⟨h₁,h₂⟩ := hi
  rw [slots_iff hv,show i-4+9=i+5 by omega]
  exact h₂

theorem forward_nonneg (hg : ∀ y, 0 ≤ g y) (M v x : ℕ) : 0 ≤ forward M v g x := by
  unfold forward
  split
  · exact sum_nonneg fun _ _ => hg _
  exact le_rfl

theorem forward_sum (hg : ∀ y, 0 ≤ g y) (M : ℕ) (hv : 0 < v) :
    (∑ x ∈ range M, forward M v g x) ≤ 9*v*∑ x ∈ range M, g x := by
  have hz (x : ℕ) (_ : x ∈ range M) (h : M < (x/v+1)*v) : forward M v g x = 0 := by
    have hn : ¬inside M v (x/v) :=
      fun hh => h.not_ge ((Nat.mul_le_mul_right v (by omega : x/v+1 ≤ x/v+5)).trans hh.2)
    rw [forward,ite_eq_right hn]
  refine (le_sum_cells M hv _ (fun x _ => forward_nonneg hg M v x) hz).trans ?_
  let H := fun i => ∑ y ∈ bar (i*v) (9*v), g y
  let J := (slots M 1 v).filter (inside M v)
  let a := fun i : ℕ => i-4
  have hi : Set.InjOn a (J : Set ℕ) := by
    intro i hi j hj he
    have h₁ := (mem_filter.mp hi).2.1
    have h₂ := (mem_filter.mp hj).2.1
    unfold a at he
    omega
  have hsub : J.image a ⊆ slots M 9 v := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact inside_slots (mem_filter.mp hj).2 hv
  have hsum : ∑ i ∈ J, H (a i) ≤ 9*∑ x ∈ range M, g x := by
    rw [←sum_image hi]
    refine (sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ =>
      sum_nonneg fun _ _ => hg _)).trans ?_
    simpa only [Nat.cast_ofNat,deck] using deck_sum M 9 hv g (fun x _ => hg x)
  have he (i : ℕ) (_ : i ∈ slots M 1 v) :
      (∑ x ∈ bar (i*v) v, forward M v g x) =
      (v:ℝ) * (if inside M v i then H (a i) else 0) := by
    have ha (x : ℕ) (hx : x ∈ bar (i*v) v) :
        forward M v g x = if inside M v i then H (a i) else 0 := by
      rw [forward,(cell_iff hv).mp hx]
    rw [sum_congr rfl ha,sum_const,bar_size,nsmul_eq_mul]
  rw [sum_congr rfl he,←mul_sum,←sum_filter,mul_comm 9,mul_assoc]
  exact mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg v)

end Directions.BandGap.Lift.Polar
