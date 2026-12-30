/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.StairGeneral
/-!
# A finite test for crossing below the previous plateau

For a fixed k, a normalized cost below 1/k excludes every order
in [n/k, 2n]. The subsequent geometric argument needs only that test.
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical Topology

namespace Directions.BandGap.Lift.Drop

open Arithmetic Arithmetic.Stair

def height (n d : ℕ) : ℝ :=
  loglog n / (Real.exp (-Real.eulerMascheroniConstant) / 2 * n) * d

def Narrow (k n d : ℕ) : Prop :=
  ∀ t : ℕ, n ≤ k*t → t ≤ 2*n → 2*d < t.totient

variable {n k d t : ℕ} {ε : ℝ}

theorem narrow (hk : 0 < k) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, height n d ≤ 1/(k:ℝ) - ε → Narrow k n d := by
  let A := Real.exp (-Real.eulerMascheroniConstant) / 2
  have ha : 0 < A := by unfold A;positivity
  have hr : A * (1/(k:ℝ)-ε) <
      Real.exp (-Real.eulerMascheroniConstant) * (1/(k:ℝ))/2 := by
    have he : Real.exp (-Real.eulerMascheroniConstant) * (1/(k:ℝ))/2 =
        A*(1/(k:ℝ)) := by unfold A;ring
    rw [he]
    exact mul_lt_mul_of_pos_left (by linarith) ha
  filter_upwards [eventually_ge_atTop 1,loglog_atTop.eventually (eventually_ge_atTop 0),
    Stair.lower (by positivity : (0:ℝ) < 1/k) hr] with n hn hl htop d hd t ht ht'
  have hx : 1/(k:ℝ) * n ≤ t := by
    rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity),mul_comm]
    exact_mod_cast ht
  have ht₀ : 0 < t := by
    by_contra! h
    rw [show t = 0 by omega,mul_zero] at ht
    omega
  have hb := (mul_le_mul_of_nonneg_left hd ha.le).trans_lt (htop t hx ht')
  have he : A * height n d = loglog n * d / n := by
    change A * (loglog n / (A*n) * d) = _
    field_simp
  rw [he,value,mul_assoc,phiRatio_mul ht₀,div_lt_div_iff₀ (by positivity) (by positivity)] at hb
  by_contra! hh
  have hu : (t.totient:ℝ) ≤ 2*d := by exact_mod_cast hh
  linarith only [hb,mul_le_mul_of_nonneg_left hu
    (show (0:ℝ) ≤ loglog n * n by positivity)]

theorem Narrow.strict (h : Narrow k n d) (hk : 0<k) (ht : n = (k+1)*t)
    (hd : t.totient ∣ 2*d) (hp : 0<d) : Even t ∧ 2*d = t.totient := by
  have h₁ : t ≤ k*t := Nat.le_mul_of_pos_left _ hk
  have h₂ : n ≤ k*(2*t) := by
    rw [ht,add_mul,one_mul,mul_left_comm k 2]
    omega
  have h₃ := h (2*t) h₂ (by rw [ht,add_mul,one_mul];omega)
  rcases Nat.even_or_odd t with h₄|h₄
  · rw [Nat.totient_mul_of_dvd (even_iff_two_dvd.mp h₄)] at h₃
    refine ⟨h₄,?_⟩
    have h₅ := Nat.le_of_dvd (by omega : 0<2*d) hd
    obtain ⟨r,hr⟩ := hd
    by_cases hy : 2 ≤ r
    · have := Nat.mul_le_mul_left t.totient hy
      rw [mul_comm _ 2,←hr] at this
      omega
    interval_cases r <;> simp only [mul_zero,mul_one] at hr <;> omega
  rw [Nat.totient_two_mul_of_odd h₄] at h₃
  exact (h₃.not_ge (Nat.le_of_dvd (by omega) hd)).elim

end Directions.BandGap.Lift.Drop
