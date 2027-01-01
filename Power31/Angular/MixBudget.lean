/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Angular.MarkedBank
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Polar

open Real

open Topology
variable {M k b d N l : ℕ} {t : ℕ → ℕ} {w : ℕ → ℝ} {α : Type*}

/-- Discounting the velocity resolutions independently of the rank scales. -/
def discount (l : ℕ) := (1 / 2 : ℝ)^l

theorem disc_pos (l : ℕ) : 0 < discount l := by unfold discount; positivity

theorem disc_step (l : ℕ) : discount (l+1) = discount l / 2 := by
  rw [discount,pow_succ,discount,mul_one_div]

theorem sum_div_const (s : Finset α) (f : α → ℝ) (b : ℝ) :
    ∑ i ∈ s, f i / b = (∑ i ∈ s, f i) / b := by
  simp only [div_eq_mul_inv,sum_mul]

theorem disc_sum (j : ℕ) : (∑ l ∈ range j, discount l) ≤ 2 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ']
    simp only [disc_step,sum_div_const,show discount 0 = 1 by norm_num [discount]]
    linarith

theorem disc_moment (j : ℕ) : (∑ l ∈ range j, discount l * (l+1:ℝ)) ≤ 4 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ']
    have hh : ∀ l : ℕ, discount (l+1) * ((↑(l+1:ℕ):ℝ)+1) =
        (discount l * ((l:ℝ)+1) + discount l)/2 := by
      intro l
      rw [disc_step,Nat.cast_add,Nat.cast_one]
      ring
    simp only [hh,sum_div_const,sum_add_distrib,show discount 0 = 1 by norm_num [discount],
      Nat.cast_zero]
    linarith only [ih,disc_sum j]

def mix (V : ℕ → ℕ → ℕ → ℝ) (a n : ℕ) := ∑' l, discount l * V l a n

def partialMix (j : ℕ) (V : ℕ → ℕ → ℕ → ℝ) (a n : ℕ) :=
  ∑ l ∈ range j, discount l * V l a n

theorem disc_summable {f : ℕ → ℝ} {B : ℝ} (hf : ∀ i, 0 ≤ f i) (hb : ∀ i, f i ≤ B) :
    Summable fun l => discount l * f l :=
  Summable.of_nonneg_of_le (fun l => mul_nonneg (disc_pos _).le (hf l))
    (fun l => mul_le_mul_of_nonneg_left (hb l) (disc_pos _).le)
    ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_right B)

theorem partial_bound (j : ℕ) (V : ℕ → ℕ → ℕ → ℝ)
    (h : ∀ l a n, 0 ≤ V l a n) (a n : ℕ) :
    energy (partialMix j V) a n ≤ 2 * ∑ l ∈ range j, discount l * energy (V l) a n := by
  have hn : ∀ l, 0 ≤ discount l * (V l a n)^2 :=
    fun l => mul_nonneg (disc_pos l).le (sq_nonneg _)
  have hh := finite_sq_bound (range j)
    (fun l _ => mul_nonneg (disc_pos l).le (h l a n))
    (fun l _ => (disc_pos l).le) (fun l _ => hn l)
    (fun l _ => le_of_eq (by ring))
  have hu := hh.trans (mul_le_mul_of_nonneg_right (disc_sum j) (sum_nonneg fun l _ => hn l))
  refine (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg n : (0:ℝ) ≤ n)).trans ?_
  simp only [mul_sum,energy]
  exact sum_le_sum fun _ _ => le_of_eq (by ring)

theorem partial_bank (V : ℕ → ℕ → ℕ → ℝ) (h : ∀ l a n, 0 ≤ V l a n)
    {C : ℝ} (hC : 0 ≤ C) (hk : 0 < k) (hb : 0 < b)
    (hv : ∀ l : ℕ, bank M k b d (energy (V l)) ≤ (l+1:ℝ)*C) (j : ℕ) :
    bank M k b d (energy (partialMix j V)) ≤ 8*C := by
  refine le_trans (bank_mono hk hb (fun a n _ _ => partial_bound j V h a n)) ?_
  rw [bank_mul,bank_comm M k b d (range j) (fun l a n => discount l * energy (V l) a n)]
  simp only [bank_mul]
  have hh := sum_le_sum (s:=range j) fun l _ =>
    mul_le_mul_of_nonneg_left (hv l) (disc_pos l).le
  simp only [←mul_assoc,←sum_mul] at hh
  linarith only [hh,mul_le_mul_of_nonneg_right (disc_moment j) hC]

theorem err_one (Z : Finset α) (z : ℕ → α) (a n : ℕ) : err Z z a n ≤ 1 := by
  apply div_le_one_of_le₀ _ (Nat.cast_nonneg _)
  refine le_trans (sum_le_sum fun x (_ : x ∈ Z) => error_upper (face z x) a n) ?_
  have h := sum_fiberwise_eq_sum_filter (bar a n) Z z (fun _ => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at h
  simp only [hits,filter_face,h]
  exact Nat.cast_le.mpr ((card_filter_le ..).trans (bar_size ..).le)

theorem mix_budget (Z : ℕ → Finset α) (z : ℕ → ℕ → α)
    (hz : ∀ l, Marks M (Z l) (z l)) (hd : 0 < M) (hk : Odd k) (hb : 0 < b)
    (h : ∀ l, Dominates M t w (z l)) (ht : Monotone t)
    (hw : ∀ l : ℕ, (Z l).card ≤ N*2^l) (hN : N ≤ b) (d : ℕ) :
    bank M k b d (energy (mix fun l => err (Z l) (z l))) ≤
      6176 * (k * ∑ i ∈ range M, toll N t w i) := by
  let V := fun l => err (Z l) (z l)
  let C := 772 * (k * ∑ i ∈ range M, toll N t w i)
  have hC : 0 ≤ C := mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _)
    (sum_nonneg fun _ hi => zero_le_one.trans ((h 0).toll_one N hi)))
  have hk' : 0 < k := by have := Nat.odd_iff.mp hk; omega
  have hV : ∀ l a n, 0 ≤ V l a n := fun _ _ _ => err_nonneg ..
  have hv : ∀ l : ℕ, bank M k b d (energy (V l)) ≤ (l+1:ℝ)*C := by
    intro l
    refine ((hz l).bank_charge hd hk hb (h l) ht (hw l) hN d).trans (le_of_eq ?_)
    unfold C
    ring
  have hl : ∀ a n, Tendsto (fun j => partialMix j V a n) atTop (𝓝 (mix V a n)) :=
    fun a n => (disc_summable (f:=fun l => V l a n) (fun _ => err_nonneg ..)
      (fun _ => err_one ..)).tendsto_sum_tsum_nat
  have hm : Tendsto (fun j => bank M k b d (energy (partialMix j V))) atTop
      (𝓝 (bank M k b d (energy (mix V)))) := by
    apply tendsto_finsetSum
    intro r _
    apply tendsto_finsetSum
    intro i _
    exact tendsto_const_nhds.mul ((hl _ _).pow 2)
  refine le_trans (le_of_tendsto hm (Eventually.of_forall (partial_bank V hV hC hk' hb hv)))
    (le_of_eq ?_)
  unfold C
  ring

end Directions.BandGap.Lift.Polar
