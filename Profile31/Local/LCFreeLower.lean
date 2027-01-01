/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Local.LCFreeTrade

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace LocalSize

/-! Inversion and the leading coefficient of a free multiplier. -/

open IntermediateField
variable {d H n D P : ℕ} {q : ℂ} {v : Fin d → ℂ}

open Fibres Real

def freeError (d L : ℕ) : ℝ := 2+log ((L:ℝ)*d*exp d)

theorem free_invert {A : Finset ℂ} {e L : ℕ} (hd : 1≤d) (hL : 1≤L)
    (ha : 2≤A.card) (hl : 1≤log (log A.card)) (ht : Transcendental ℚ q)
    (hv : LinearIndependent ℚ⟮q⟯ v) (hm : Action A e q) (hs : ∀ i, Step A (L*e) (v i)) :
    let k := (A.card:ℝ)
    d*k*(log (log k)-log (log (log k))-freeError d L) ≤ (e:ℝ)*log k := by
  have ha' := card_pos.mp (show 0<A.card by omega)
  let i : Fin d := ⟨0,hd⟩
  have hp := Dimension.step_pos ha' (hv.ne_zero i) (hs i)
  have he : 0<e := (Nat.pos_of_mul_pos_left hp)
  have hk : 1<(A.card:ℝ) := by exact_mod_cast (show 1<A.card by omega)
  have hd' : (1:ℝ)≤d := by exact_mod_cast hd
  have hL' : (1:ℝ)≤L := by exact_mod_cast hL
  have hc := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hL' hd')
    (one_le_exp (show 0≤(d:ℝ) by positivity))
  have hk' : 0<(A.card:ℝ) := zero_lt_one.trans hk
  have hh := free_trade ha' ht hv hm hs hp he
  rw [Nat.cast_mul] at hh
  have hz : (A.card:ℝ)*(log ((A.card:ℝ)/((L*d*exp (d:ℝ))*((e:ℝ)/d)))-1) ≤
      ((e:ℝ)/d)*(1+log A.card) := by
    rw [show (L*d*exp (d:ℝ))*((e:ℝ)/d) = (L:ℝ)*e*exp d by field_simp,
      ←div_div,log_div (by positivity) (by positivity),log_exp,div_mul_eq_mul_div,
      le_div_iff₀ (by positivity)]
    by_cases hu : e≤A.card
    · linarith only [hh,mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hu)
        (show 0≤(d:ℝ) by positivity),mul_le_mul_of_nonneg_left hd'
          (show 0≤(d:ℝ)*A.card by positivity),Nat.cast_nonneg (α:=ℝ) e]
    have hn := log_nonpos (by positivity : 0≤(A.card:ℝ)/(L*e))
      ((div_le_one (by positivity)).mpr
        ((Nat.cast_le.mpr (le_of_not_ge hu)).trans (le_mul_of_one_le_left (by positivity) hL')))
    have hl' := log_nonneg hk.le
    exact (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hk'.le (by linarith)) (by positivity)).trans (by positivity)
  have hf := Fibres.inverse hk hl (by positivity) hc hz
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at hf
  dsimp only [freeError]
  linarith only [hf]

end LocalSize

end ComplexGap

end Directions.Critical
