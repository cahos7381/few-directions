/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Windows.AngleCover

/-!
# Counting changes of ordering of absolute projections
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Angles

open Wiring Rank.Projection
variable {P A X U Y : Finset ℂ} {K n M C B D H L R S T q k m t i j a b : ℕ}
  {x y z u p w : ℂ} {e : ℂ × ℂ}

def strip (P : Finset ℂ) (S k : ℕ) :=
  (range (slopeSet P).card).filter fun j => j / S = k

theorem strip_lt {l : ℕ} (hi : i ∈ strip P S k) (hj : j ∈ strip P S l) (h : k < l) :
    tilt P i < tilt P j := by
  obtain ⟨_,hi⟩ := mem_filter.mp hi
  obtain ⟨hb,hj⟩ := mem_filter.mp hj
  apply tilt_strict _ (mem_range.mp hb)
  by_contra! hn
  exact h.not_ge (by rw [←hi,←hj]; exact Nat.div_le_div_right hn)

def change (P : Finset ℂ) (S : ℕ) (v : ℂ) (k : ℕ) :=
  ∃ i ∈ strip P S k, ∃ j ∈ strip P S k,
    level (tilt P i) v ≤ 0 ∧ 0 ≤ level (tilt P j) v ∧
    level (tilt P i) v < level (tilt P j) v

theorem change_order (h : change P S u a) (h' : change P S u b) : b ≤ a := by
  by_contra! hlt
  obtain ⟨i,hi,j,hj,hi',hj',he⟩ := h
  obtain ⟨k,hk,t,ht,hk',ht',_⟩ := h'
  unfold level at hi' hj' he hk' ht'
  rcases lt_trichotomy u.re 0 with h|h|h
  · linarith only [hj',hk',mul_lt_mul_of_neg_right (strip_lt hj hk hlt) h]
  · simp [h] at he
  linarith only [hi',ht',mul_lt_mul_of_pos_right (strip_lt hi ht hlt) h]

theorem change_count (P : Finset ℂ) (S : ℕ) (J : Finset ℕ) (v : ℂ) :
    (J.filter (change P S v)).card ≤ 1 :=
  card_le_one.mpr fun _ ha _ hb =>
    le_antisymm (change_order (mem_filter.mp hb).2 (mem_filter.mp ha).2)
      (change_order (mem_filter.mp ha).2 (mem_filter.mp hb).2)

theorem level_sub (r : ℝ) (u v : ℂ) : level r (u-v) = level r u-level r v := by
  simp only [level,Complex.sub_re,Complex.sub_im]
  ring

theorem level_add (r : ℝ) (u v : ℂ) : level r (u+v) = level r u+level r v := by
  simp only [level,Complex.add_re,Complex.add_im]
  ring

theorem cross_real {a b c d : ℝ} (h : |a| ≤ |b|) (hl : |d| < |c|) :
    (a-b ≤ 0 ∧ 0 < c-d) ∨ (c-d < 0 ∧ 0 ≤ a-b) ∨
      (a+b ≤ 0 ∧ 0 < c+d) ∨ (c+d < 0 ∧ 0 ≤ a+b) := by
  rcases le_total 0 b with hb|hb <;> rcases lt_or_ge c 0 with hc|hc
  · rw [abs_of_nonneg hb,abs_le] at h
    rw [abs_of_neg hc,abs_lt] at hl
    exact Or.inr (Or.inr (Or.inr ⟨by linarith,by linarith⟩))
  · rw [abs_of_nonneg hb,abs_le] at h
    rw [abs_of_nonneg hc,abs_lt] at hl
    exact Or.inl ⟨by linarith,by linarith⟩
  · rw [abs_of_nonpos hb,abs_le] at h
    rw [abs_of_neg hc,abs_lt] at hl
    exact Or.inr (Or.inl ⟨by linarith,by linarith⟩)
  rw [abs_of_nonpos hb,abs_le] at h
  rw [abs_of_nonneg hc,abs_lt] at hl
  exact Or.inr (Or.inr (Or.inl ⟨by linarith,by linarith⟩))

theorem order_change (hi : i ∈ strip P S k) (hj : j ∈ strip P S k)
    (hp : |level (tilt P i) u| ≤ |level (tilt P i) w|)
    (hq : |level (tilt P j) w| < |level (tilt P j) u|) :
    change P S (u-w) k ∨ change P S (u+w) k := by
  have h := cross_real hp hq
  simp only [← level_add,← level_sub] at h
  rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩|⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact .inl ⟨i,hi,j,hj,h₁,h₂.le,h₁.trans_lt h₂⟩
  · exact .inl ⟨j,hj,i,hi,h₁.le,h₂,h₁.trans_le h₂⟩
  · exact .inr ⟨i,hi,j,hj,h₁,h₂.le,h₁.trans_lt h₂⟩
  exact .inr ⟨j,hj,i,hi,h₁.le,h₂,h₁.trans_le h₂⟩

end Directions.BandGap.Lift.Angles
