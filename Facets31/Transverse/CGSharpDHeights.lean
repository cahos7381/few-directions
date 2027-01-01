/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Transverse.CGSharpDPaths

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.SharpD

/-! A finite discounted path count gives a logarithmic potential at
each site, with a small slack per step. -/

open Real Fibres LocalSize

variable {q y : ℂ} {X B : Finset ℂ} {d i N : ℕ} {v : Fin d → ℂ} {C : Coordinates q v} {β δ : ℝ}

def weight (X : Finset ℂ) (C : Coordinates q v) (β : ℝ) (i : ℕ) (y : ℂ) :=
  ∑ j∈range (i+1), β^j*((starts C X j y).card:ℝ)

theorem weight_one (X : Finset ℂ) (C : Coordinates q v) (hβ : 0<β) (i : ℕ) (y : ℂ) :
    1≤weight X C β i y := by
  let f (j : ℕ) := β^j*((starts C X j y).card:ℝ)
  have h : f 0=1 := by simp [f,starts]
  rw [←h]
  exact single_le_sum (f:=f) (fun _ _ => by unfold f;positivity)
    (mem_range.mpr (by omega))

theorem weight_upper (hX : X⊆B) (hy : y∈B) (hβ : 0<β) (h₁ : β≤1)
    (C : Coordinates q v) (i : ℕ) : weight X C β i y ≤ (B.card:ℝ)*(i+1:ℝ) := by
  unfold weight
  calc
    _ ≤ ∑ _j∈range (i+1), (B.card:ℝ) := by
      refine sum_le_sum fun j _ => ?_
      exact (mul_le_of_le_one_left (Nat.cast_nonneg _) (pow_le_one₀ hβ.le h₁)).trans
        (Nat.cast_le.mpr (card_le_card (starts_subset hX hy C j)))
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,mul_comm]

theorem weight_step (hq : q≠0) (hf : FreeTo q N) (hi : i<N)
    (C : Coordinates q v) (X : Finset ℂ) (β : ℝ) (y : ℂ) :
    weight X C β (i+1) y=1+β*(∑ x∈pred C X y, weight X C β i x) := by
  unfold weight
  rw [sum_range_succ',show β^0*((starts C X 0 y).card:ℝ)=1 by simp [starts],
    add_comm _ (1:ℝ),sum_comm (s:=pred C X y),mul_sum]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  rw [count_step hq hf (show j<N by have := mem_range.mp hj;omega),Nat.cast_sum,
    pow_succ',←mul_sum,mul_assoc]

theorem transfer (hq : q≠0) (hf : FreeTo q N) (hi : i<N)
    (hX : X⊆B) (hy : y∈B) (hβ : 0<β) (hc : β^(i+1)*B.card≤1) :
    β*(∑ x∈pred C X y, weight X C β i x) ≤ weight X C β i y := by
  have he := weight_step hq hf hi C X β y
  have ht : weight X C β (i+1) y =
      weight X C β i y+β^(i+1)*((starts C X (i+1) y).card:ℝ) := by
    unfold weight
    rw [sum_range_succ]
  have hh := (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (card_le_card (starts_subset hX hy C (i+1))))
    (pow_nonneg hβ.le (i+1))).trans hc
  linarith only [he,ht,hh]

structure Heights (B X : Finset ℂ) (C : Coordinates q v) (δ H : ℝ) (h : ℂ → ℝ) : Prop where
  lower : ∀ x∈B, 0≤h x
  upper : ∀ x∈B, h x≤H
  step : ∀ y∈B, (pred C X y).Nonempty →
    let m := ((pred C X y).card:ℝ)
    (∑ x∈pred C X y, h x)+m*log m ≤ m*(h y+δ)

theorem heights (hq : q≠0) (hf : FreeTo q N) (hi : i<N) (hX : X⊆B)
    (hδ : 0<δ) (hc : log B.card≤((i:ℝ)+1)*δ) :
    ∃ h : ℂ → ℝ, Heights B X C δ (log B.card+log ((i:ℝ)+1)) h := by
  let β := exp (-δ)
  have hβ : 0<β := exp_pos _
  have hβ' : β≤1 := exp_le_one_iff.mpr (by linarith)
  have hb : β^(i+1)*B.card ≤ 1 := by
    by_cases hm : B.card=0
    · simp [hm]
    have hx : 0<(B.card:ℝ) := by positivity
    rw [←log_le_log_iff (by positivity) (by norm_num),log_mul (by positivity) hx.ne',
      log_pow,log_exp,log_one,Nat.cast_add,Nat.cast_one]
    linarith
  let h (x : ℂ) := log (weight X C β i x)
  have hh (x : ℂ) : 0<weight X C β i x := zero_lt_one.trans_le (weight_one X C hβ i x)
  refine ⟨h,fun x _ => log_nonneg (weight_one X C hβ i x),?_,?_⟩
  · intro x hx
    have hx' := Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr (show B.Nonempty from ⟨_,hx⟩))
    rw [←log_mul hx'.ne' (by positivity)]
    exact log_le_log (hh x) (weight_upper hX hx hβ hβ' C i)
  intro y hy hz
  have hu := Sharp.log_average hz (fun x _ => hh x) (hh y) hβ (transfer hq hf hi hX hy hβ hb)
  rw [show log β = -δ by exact log_exp _,sub_neg_eq_add] at hu
  exact hu

end Directions.Critical.ComplexGap.SharpD
