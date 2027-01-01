/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Transverse.CGSharpDClasses

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.SharpD

/-! The simplex power inequality gives its exact logarithmic
supporting lines. The term log(d!) is retained throughout. -/

open Real

variable {d : ℕ} {m e t R : ℝ}

structure Expansion (d : ℕ) (m e : ℝ) : Prop where
  one : 1≤m
  pos : 0<e
  entropy : (d:ℝ)*log ((d:ℝ)*m/e) ≤ log m+log (d.factorial:ℝ)

theorem Expansion.of_power {m e : ℕ} (hd : 1≤d) (hm : 0<m)
    (h : d^d*m^(d-1) ≤ d.factorial*e^d) : Expansion d m e := by
  have he : 0<e := by
    by_contra! hu
    have h' : 0<d^d*m^(d-1) := by positivity
    rw [Nat.eq_zero_of_le_zero hu,zero_pow (by omega : d≠0),mul_zero] at h
    omega
  have hd' : 0<(d:ℝ) := by positivity
  have hm' : 0<(m:ℝ) := by positivity
  have he' : 0<(e:ℝ) := by positivity
  have hf : 0<(d.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hu : (d:ℝ)^d*(m:ℝ)^(d-1) ≤ (d.factorial:ℝ)*(e:ℝ)^d := by exact_mod_cast h
  have hv := log_le_log (by positivity) hu
  rw [log_mul (by positivity) (by positivity),log_mul hf.ne' (by positivity),
    log_pow,log_pow,log_pow,Nat.cast_sub hd,Nat.cast_one] at hv
  refine ⟨Nat.one_le_cast.mpr hm,he',?_⟩
  rw [log_div (by positivity) he'.ne',log_mul hd'.ne' hm'.ne']
  linarith only [hv]

theorem factorial_nonneg (d : ℕ) : 0≤log (d.factorial:ℝ) :=
  log_nonneg (Nat.one_le_cast.mpr (Nat.factorial_pos _))

theorem factorial_upper (d : ℕ) : log (d.factorial:ℝ)≤(d:ℝ)*log d := by
  have hu : (d.factorial:ℝ)≤(d:ℝ)^d := by exact_mod_cast Nat.factorial_le_pow d
  rw [←log_pow]
  exact log_le_log (Nat.cast_pos.mpr (Nat.factorial_pos _)) hu

theorem Expansion.ratio (h : Expansion d m e) (hd : 1≤d) (hl : log m<(d:ℝ)*R) :
    m≤e*exp R := by
  have hd' : 0<(d:ℝ) := by positivity
  have hm := zero_lt_one.trans_le h.one
  have he := h.pos
  have hu := h.entropy
  rw [mul_div_assoc,log_mul hd'.ne' (by positivity)] at hu
  rw [mul_comm,←div_le_iff₀ he,←log_le_iff_le_exp (by positivity)]
  apply le_of_mul_le_mul_left _ hd'
  linarith only [hu,hl,factorial_upper d]

theorem Expansion.support (h : Expansion d m e) (hd : 1≤d) (ht : 0<t) :
    m*((d:ℝ)*(1+log t)-log (d.factorial:ℝ)) ≤ m*log m+e*t := by
  have hd' : 0<(d:ℝ) := by positivity
  have hm := zero_lt_one.trans_le h.one
  have he := h.pos
  have hu := log_le_sub_one_of_pos (show 0<t/((d:ℝ)*m/e) by positivity)
  rw [log_div ht.ne' (by positivity)] at hu
  field_simp at hu
  linarith only [hu,mul_le_mul_of_nonneg_left h.entropy hm.le]

end Directions.Critical.ComplexGap.SharpD
