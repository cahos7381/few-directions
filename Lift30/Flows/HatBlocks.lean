module

public import Lift30.Flows.PairSignal
public import Lift30.Flows.InterpolatedMean

/-! # Replacing a sorted spatial row by finite block means

The hat function is a difference of two nondecreasing ramps. Its
total variation along any sorted row is at most two, even with ties
and arbitrary nonuniform spacings. All sums below are finite.
-/

@[expose] public section
noncomputable section
namespace Lift30

open Finset

def ramp (x : ℝ) : ℝ := min 1 (max 0 x)

def hat (x : ℝ) : ℝ := ramp (1+2*x) - ramp (2*x)

theorem ramp_mono : Monotone ramp := by
  intro x y h
  exact min_le_min le_rfl (max_le_max le_rfl h)

theorem ramp_nonneg (x : ℝ) : 0 ≤ ramp x :=
  le_min zero_le_one (le_max_left _ _)

theorem ramp_le (x : ℝ) : ramp x ≤ 1 := min_le_left _ _

theorem hat_nonneg (x : ℝ) : 0 ≤ hat x := sub_nonneg.mpr (ramp_mono (by linarith))

theorem hat_le (x : ℝ) : hat x ≤ 1 :=
  (sub_le_self _ (ramp_nonneg _)).trans (ramp_le _)

theorem hat_zero : hat 0 = 1 := by norm_num [hat,ramp]

theorem hat_outside {x : ℝ} (h : 1/2 ≤ |x|) : hat x = 0 := by
  unfold hat ramp
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx] at h
    rw [max_eq_right (by linarith : 0 ≤ 1+2*x),max_eq_right (by linarith : 0 ≤ 2*x),
      min_eq_left (by linarith : 1 ≤ 1+2*x),min_eq_left (by linarith : 1 ≤ 2*x),sub_self]
  · rw [abs_of_neg hx] at h
    rw [max_eq_left (by linarith : 1+2*x ≤ 0),max_eq_left (by linarith : 2*x ≤ 0),sub_self]

theorem hat_cont : Continuous hat := by unfold hat ramp; fun_prop

def blockMean (m : ℕ) (a : ℕ → ℝ) (k : ℕ) : ℝ :=
  (∑ l ∈ range m, a (k+l))/m

def weightedRow (N : ℕ) (w a : ℕ → ℝ) : ℝ := ∑ i ∈ range N, w i*a i

private theorem monotone_step (N : ℕ) (w a : ℕ → ℝ) {B : ℝ}
    (hm : Monotone w) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) (hB : 0 ≤ B)
    (ha : ∀ i ≤ N, |a i| ≤ B) :
    |weightedRow N w (fun i => a (i+1))-weightedRow N w a| ≤ 2*B := by
  let r := fun i => (w (i+1)-w i)*a (i+1)
  have h₀ : weightedRow N w (fun i => a (i+1))-weightedRow N w a =
      (w N*a N-w 0*a 0) - ∑ i ∈ range N, r i := by
    have ht := sum_range_sub (fun i => w i*a i) N
    unfold weightedRow
    rw [← ht,← sum_sub_distrib,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    unfold r
    ring
  have h₁ : |∑ i ∈ range N, r i| ≤ (w N-w 0)*B := by
    rw [← sum_range_sub w N,sum_mul]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro i hi
    have hn := sub_nonneg.mpr (hm (Nat.le_succ i))
    unfold r
    rw [abs_mul,abs_of_nonneg hn]
    exact mul_le_mul_of_nonneg_left (ha _ (mem_range.mp hi)) hn
  have h₂ : ∀ i ≤ N, |w i*a i| ≤ w i*B := by
    intro i hi
    rw [abs_mul,abs_of_nonneg (hw i).1]
    exact mul_le_mul_of_nonneg_left (ha i hi) (hw i).1
  rw [h₀]
  apply (abs_sub _ _).trans
  have h₃ := (abs_sub _ _).trans (add_le_add (h₂ N le_rfl) (h₂ 0 (Nat.zero_le _)))
  linarith only [h₁,h₃,mul_le_mul_of_nonneg_right (hw N).2 hB]

theorem hat_step (N : ℕ) (p a : ℕ → ℝ) {B : ℝ}
    (hm : Monotone p) (hB : 0 ≤ B) (ha : ∀ i ≤ N, |a i| ≤ B) :
    |weightedRow N (hat ∘ p) (fun i => a (i+1))-weightedRow N (hat ∘ p) a| ≤ 4*B := by
  let w := fun i => ramp (1+2*p i)
  let z := fun i => ramp (2*p i)
  have hw : Monotone w := fun _ _ he => ramp_mono (by linarith only [hm he])
  have hz : Monotone z := fun _ _ he => ramp_mono (by linarith only [hm he])
  have h₁ := monotone_step N w a hw (fun _ => ⟨ramp_nonneg _,ramp_le _⟩) hB ha
  have h₂ := monotone_step N z a hz (fun _ => ⟨ramp_nonneg _,ramp_le _⟩) hB ha
  have he : ∀ b, weightedRow N (hat ∘ p) b = weightedRow N w b-weightedRow N z b := by
    intro b
    simp only [weightedRow,Function.comp_apply,hat,w,z,sub_mul,sum_sub_distrib]
  rw [he,he,sub_sub_sub_comm]
  exact (abs_sub _ _).trans ((add_le_add h₁ h₂).trans (by linarith))

theorem hat_shift (N l : ℕ) (p a : ℕ → ℝ) {B : ℝ}
    (hm : Monotone p) (hB : 0 ≤ B) (ha : ∀ i ≤ N+l, |a i| ≤ B) :
    |weightedRow N (hat ∘ p) (fun i => a (i+l))-weightedRow N (hat ∘ p) a| ≤ 4*l*B := by
  induction l with
  | zero => simp
  | succ l ih =>
    have h₁ := hat_step N p (fun i => a (i+l)) hm hB
      (fun i hi => ha _ (by omega))
    have he : (fun i => a (i+1+l)) = (fun i => a (i+l.succ)) := by
      funext i
      congr 1
      omega
    rw [he] at h₁
    apply (abs_sub_le _ _ _).trans
    apply (add_le_add h₁ (ih (fun i hi => ha _ (by omega)))).trans
    rw [Nat.cast_succ]
    linarith

theorem weighted_block (N m : ℕ) (w a : ℕ → ℝ) :
    weightedRow N w (blockMean m a) = labelMean (range m)
      (fun l => weightedRow N w (fun i => a (i+l))) := by
  unfold weightedRow blockMean labelMean
  rw [card_range,sum_comm]
  simp only [div_eq_mul_inv,← mul_assoc,← sum_mul,← mul_sum]

theorem hat_block_estimate (N m : ℕ) (p a : ℕ → ℝ) {B : ℝ}
    (hm : Monotone p) (hB : 0 ≤ B) (hm₀ : 0 < m)
    (ha : ∀ i ≤ N+m, |a i| ≤ B) :
    |weightedRow N (hat ∘ p) a| ≤ 4*m*B + ∑ i ∈ range N, |blockMean m a i| := by
  have hne : (range m).Nonempty := ⟨0,mem_range.mpr hm₀⟩
  have hs : ∀ l ∈ range m, |weightedRow N (hat ∘ p) (fun i => a (i+l)) -
      weightedRow N (hat ∘ p) a| ≤ 4*m*B := by
    intro l hl
    have hle := (mem_range.mp hl).le
    apply (hat_shift N l p a hm hB (fun i hi => ha _ (by omega))).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr hle) (by norm_num)) hB
  have he := labelMean_error hne (f := fun l => weightedRow N (hat ∘ p) (fun i => a (i+l)))
    (g := fun _ => 4*m*B) hs
  rw [labelMean_const hne,← weighted_block,abs_sub_comm] at he
  have hb : |weightedRow N (hat ∘ p) (blockMean m a)| ≤
      ∑ i ∈ range N, |blockMean m a i| := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro i _
    rw [Function.comp_apply,abs_mul,abs_of_nonneg (hat_nonneg _)]
    exact mul_le_of_le_one_left (abs_nonneg _) (hat_le _)
  have h₀ := abs_sub_le (weightedRow N (hat ∘ p) a)
    (weightedRow N (hat ∘ p) (blockMean m a)) 0
  rw [sub_zero,sub_zero] at h₀
  exact h₀.trans (add_le_add he hb)

end Lift30
