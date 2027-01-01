/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Growth.CGShapeCover

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! A radius between consecutive fixed dilates with small multiplicative boundary. -/

namespace ComplexGap

namespace Shape

open Wulff
open scoped Topology

variable {D d M n : ℕ} {q : Fin D → ℂˣ} {κ : ℝ}

def Growth (q : Fin D → ℂˣ) (d : ℕ) (κ : ℝ) :=
  Tendsto (fun n : ℕ => size q n/(n:ℝ)^d) atTop (𝓝 κ)

def price (d : ℕ) (M : ℝ) := (d*(1+1/M)^d+1/M)/M

def volume (d : ℕ) (κ M : ℝ) := (κ+1/M)*(M+2)^d

theorem jump (f : ℕ → ℝ) (a : ℕ) (hn : 1≤n) :
    ∃ j : ℕ,a≤j ∧ j<a+n ∧ (n:ℝ)*(f (j+1)-f j) ≤ f (a+n)-f a := by
  by_contra! h
  have h₁ : ∀ i∈range n, f (a+n)-f a < (n:ℝ)*(f (a+(i+1))-f (a+i)) := by
    intro i hi
    rw [←add_assoc]
    exact h _ (by omega) (by have := mem_range.mp hi;omega)
  have hh := sum_lt_sum_of_nonempty (show (range n).Nonempty from ⟨0,mem_range.mpr hn⟩) h₁
  rw [sum_const,card_range,nsmul_eq_mul,←mul_sum,sum_range_sub (fun i => f (a+i)),add_zero] at hh
  exact (lt_irrefl _ hh)

theorem diff_bound (d : ℕ) {M : ℝ} (hM : 0<M) :
    (1+1/M)^d-1 < price d M := by
  have hp : 1≤1+1/M := le_add_of_nonneg_right (by positivity)
  have hh := sum_le_card_nsmul (range d) (fun i => (1+1/M)^i) ((1+1/M)^d)
    (fun i hi => pow_le_pow_right₀ hp (mem_range.mp hi).le)
  rw [card_range,nsmul_eq_mul] at hh
  have he := geom_sum_mul (1+1/M) d
  rw [add_sub_cancel_left] at he
  rw [price,←he,mul_one_div,div_lt_div_iff_of_pos_right hM]
  exact lt_of_le_of_lt hh (lt_add_of_pos_right _ (by positivity))

namespace Growth

variable (g : Growth q d κ)

include g

theorem dilate (hM : 1≤M) :
    Tendsto (fun n : ℕ => size q (M*n)/(n:ℝ)^d) atTop (𝓝 (κ*(M:ℝ)^d)) := by
  have ht : Tendsto (fun n : ℕ => M*n) atTop atTop :=
    tendsto_atTop_mono (f:=id) (fun n => Nat.le_mul_of_pos_left n hM) tendsto_id
  have hh := ((show Tendsto _ _ _ from g).comp ht).mul_const ((M:ℝ)^d)
  apply hh.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  simp only [Function.comp_apply,Nat.cast_mul,mul_pow]
  field_simp

theorem ratio (hκ : 0<κ) (hM : 1≤M) :
    Tendsto (fun n : ℕ => size q ((M+1)*n)/size q (M*n)-1) atTop
      (𝓝 ((1+1/(M:ℝ))^d-1)) := by
  have h₁ := g.dilate (show 1≤M+1 by omega)
  have h₂ := g.dilate hM
  have hh := (h₁.div h₂ (by positivity)).sub_const 1
  have he : κ*((↑(M+1:ℕ):ℝ)^d)/(κ*(M:ℝ)^d)=(1+1/(M:ℝ))^d := by
    rw [mul_div_mul_left _ _ hκ.ne',←div_pow,Nat.cast_add,Nat.cast_one]
    congr 1
    field_simp
  rw [he] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [Pi.div_apply,div_div_div_cancel_right₀ (by positivity : (n:ℝ)^d≠0)]

theorem window (hκ : 0<κ) (hM : 1≤M) (l : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∃ j : ℕ,
      (n:ℝ)*(size q (j+1)-size q j) ≤ price d M * size q j ∧
      size q (j+l) ≤ volume d κ M*(n:ℝ)^d := by
  have hp := (g.ratio hκ hM).eventually (gt_mem_nhds
    (diff_bound d (show 0<(M:ℝ) by positivity)))
  have hu := g.dilate (show 1≤M+2 by omega)
  have hv : κ*((↑(M+2:ℕ):ℝ)^d) < volume d κ M := by
    rw [volume,Nat.cast_add,Nat.cast_ofNat]
    exact mul_lt_mul_of_pos_right (lt_add_of_pos_right _ (by positivity)) (by positivity)
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop l,hp,
    hu.eventually (gt_mem_nhds hv)] with n hn hl hr hh
  obtain ⟨j,hj,hj',he⟩ := jump (size q) (M*n) hn
  refine ⟨j,he.trans ?_,?_⟩
  · have hz := size_pos q (M*n)
    rw [←Nat.succ_mul]
    apply le_trans _ (mul_le_mul_of_nonneg_left (size_mono q hj)
      (show 0≤price d M by unfold price;positivity))
    have hh := (div_lt_iff₀ hz).mp (sub_lt_iff_lt_add.mp hr)
    linarith only [hh]
  apply le_trans _ ((div_le_iff₀ (by positivity : 0<(n:ℝ)^d)).mp hh.le)
  apply size_mono
  rw [Nat.add_mul]
  omega

end Growth

end Shape

end ComplexGap

end Directions.Critical
