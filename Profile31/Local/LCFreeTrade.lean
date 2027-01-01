/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Local.LCFreeRows

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace LocalSize

/-! A uniform many-translation estimate for transcendental multipliers. -/

open IntermediateField
variable {d H n D P : ℕ} {q : ℂ} {v : Fin d → ℂ}

open Fibres Real

theorem stacked_cost {k e : ℝ} (hk : 0<k) (he : 0<e) (L : ℝ) (hL : 0≤L)
    {n : ℕ} (h₀ : (n:ℝ)≤k/e) (h₁ : k/e≤n+1)
    (hb : (d:ℝ)*((2*(n:ℝ)+1)*k*L-(n:ℝ)*(n+1)*e*(L+1)) ≤ k*log k) :
    (d:ℝ)*(k/e) * (L-1) ≤ d+log k := by
  have hu : k*(k/e) ≤ (2*(n:ℝ)+1)*k - (n:ℝ)*(n+1)*e := by
    rw [←mul_div_assoc,div_le_iff₀ he]
    rw [le_div_iff₀ he] at h₀
    rw [div_le_iff₀ he] at h₁
    nlinarith only [mul_nonneg (sub_nonneg.mpr h₀) (sub_nonneg.mpr h₁)]
  have hv : (n:ℝ)*(n+1)*e ≤ k*(k/e+1) := by
    rw [mul_right_comm]
    exact mul_le_mul ((le_div_iff₀ he).mp h₀) (by linarith) (by positivity) hk.le
  apply le_of_mul_le_mul_left _ hk
  linarith only [hb,mul_le_mul_of_nonneg_right hu (show 0≤L*d by positivity),
    mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg d)]

theorem free_trade {A : Finset ℂ} {e p : ℕ}
    (ha : A.Nonempty) (ht : Transcendental ℚ q) (hv : LinearIndependent ℚ⟮q⟯ v)
    (hd : Action A e q) (hs : ∀ i, Step A p (v i)) (hp : 0<p) (he : 0<e) :
    (d:ℝ)*A.card * (log ((A.card:ℝ)/p)-1) ≤ (e:ℝ) * (d+log (A.card:ℝ)) := by
  have h₀ := card_pos.mpr ha
  have hk : 0<(A.card:ℝ) := by positivity
  have he' : 0<(e:ℝ) := by positivity
  have hp' : 0<(p:ℝ) := by positivity
  have hh := log_nonneg (show 1≤(A.card:ℝ) by exact_mod_cast h₀)
  by_cases h : p≤A.card
  · obtain ⟨_,_,hh⟩ := hd
    have hv' : 0≤log ((A.card:ℝ)/p) := log_nonneg ((one_le_div hp').mpr (by exact_mod_cast h))
    have hl := stacked_cost hk he' _ hv'
      (Nat.floor_le (by positivity)) (Nat.lt_floor_add_one _).le (stack_bound ht hv hh hs hp h _)
    rwa [←mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ he',mul_comm ((d:ℝ)+_)] at hl
  have hx := log_nonpos (by positivity : 0≤(A.card:ℝ)/p)
    ((div_le_one hp').mpr (by exact_mod_cast (le_of_not_ge h)))
  exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)).trans (by positivity)

end LocalSize

end ComplexGap

end Directions.Critical
