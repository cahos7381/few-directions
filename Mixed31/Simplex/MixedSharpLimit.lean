/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.Simplex.MixedSharpVolume

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Inverting the volume estimate uniformly in the multiplier tuple. -/

namespace ComplexGap

namespace MixedSharp

open Wulff
open scoped Topology

variable {d r n b k h c m : ℕ} {q : Fin (d+1) → ℂˣ} {S : Finset Chart}
  {A B W : Finset ℂ} {x : ℂ}

open Real

variable {s w : ℕ} {a : ℝ}

def rate (d r b : ℕ) := (↑(d+1:ℕ):ℝ)^(d+1)*coefficient d r b

def estimate (d r b c m s w n : ℕ) :=
  (factor (d+1:ℕ) s n w n)^(d+1) *
  (envelope d (coefficient d r b) (r*log c) (d+3+2*(r:ℝ))
    (↑((n+1)+(m+1+d):ℕ):ℝ)/(n:ℝ)^(d+1))

theorem envelope_limit (d l : ℕ) (a g h : ℝ) :
    Tendsto (fun n : ℕ => envelope d a g h (↑(n+l:ℕ):ℝ)/(n:ℝ)^(d+1)) atTop (𝓝 a) := by
  have ht : Tendsto (fun n : ℕ => (↑(n+l:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat l)
  have h₁ := ((tendsto_const_nhds (x:=g)).div_atTop ht).const_add a
  have h₂ := (isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ht).const_mul h
  have h₃ := ((vanishes l).const_add 1).pow (d+1)
  have hc := (h₁.add h₂).mul h₃
  rw [add_zero,mul_zero,add_zero,add_zero,one_pow,mul_one] at hc
  apply hc.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  simp only [Function.comp_apply,id_eq,envelope]
  have he : 1+(l:ℝ)/n=(↑(n+l:ℕ):ℝ)/(n:ℝ) := by push_cast;field_simp
  rw [he,div_pow,mul_div_assoc]

theorem estimate_limit (d r b c m s w : ℕ) :
    Tendsto (estimate d r b c m s w) atTop (𝓝 (rate d r b)) := by
  have hf : Tendsto (fun n : ℕ => factor (d+1:ℕ) s n w n)
      atTop (𝓝 (↑(d+1:ℕ):ℝ)) := by
    simpa only [factor,add_zero] using
      ((vanishes s).const_add (↑(d+1:ℕ):ℝ)).add (vanishes (s*((w:ℝ)+1)))
  have he := envelope_limit d (1+(m+1+d)) (coefficient d r b) (r*log c) (d+3+2*(r:ℝ))
  unfold estimate
  simpa only [rate,Nat.add_assoc] using (hf.pow (d+1)).mul he

theorem scale (d r b c m s w : ℕ) (hb : 1≤b) (hc : 1≤c) (ha : rate d r b<a) :
    ∀ᶠ k : ℕ in atTop,w≤k ∧ ∃ n : ℕ,1≤n ∧ cap d r b c m n≤k ∧
      (factor (d+1:ℕ) s n w n/n)^(d+1)*log k<a := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((eventually_ge_atTop 1).and
    ((estimate_limit d r b c m s w).eventually (gt_mem_nhds ha)))
  have hN' := (hN N le_rfl).1
  let f := fun n : ℕ => (cap d r b c m n:ℝ)
  have hf : ∀ n : ℕ,1≤n → (n:ℝ)≤f n := fun n hn => Nat.cast_le.mpr (cap_lower d r m hb hc hn)
  filter_upwards [eventually_ge_atTop w,eventually_ge_atTop 1,
    eventually_ge_atTop (cap d r b c m N)] with k hw hk hl
  obtain ⟨n,hn,hlo,hhi⟩ := sandwich hf hN' (Nat.cast_le (α:=ℝ) |>.mpr hl)
  obtain ⟨hn',he⟩ := hN n hn
  refine ⟨hw,n,hn',Nat.cast_le.mp hlo,lt_of_le_of_lt ?_ he⟩
  have hu := (log_le_log (Nat.cast_pos.mpr hk : 0<(k:ℝ)) hhi.le).trans
    (cap_upper d r m hb hc (Nat.succ_pos n))
  have hp : 0≤factor (d+1:ℕ) s n w n := by unfold factor;positivity
  rw [div_pow,div_mul_eq_mul_div,estimate,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hu (by positivity))
    (pow_nonneg hp _)

end MixedSharp

end ComplexGap

end Directions.Critical
