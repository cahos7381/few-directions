/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Local.LCShift

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace LocalSize

/-! Logarithmic gain from many approximate translations. -/

namespace Frame

open Real

variable {q : ℂ} {n D P e E : ℕ} {A B : Finset ℂ} (F : Frame q n D P B)

theorem log_fraction (hB : B.Nonempty) (hD : 0<D) (hP : 0<P)
    {x : ℂ} (hx : x∈A) :
    log B.card - log ((D:ℝ)*P) + log (volume A F.pulled x) - log (volume A F.large x)
      ≤ (B.card:ℝ)*F.fraction A x/(D*P)-1 := by
  have hb : 0 < (B.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hB)
  have hm := vol_pos F.pull_zero hx
  have hn := vol_pos (F.enlarge _ F.zero) hx
  have hp : 0 < (D:ℝ)*P := by positivity
  have hf := div_pos hm hn
  have h := log_le_sub_one_of_pos (div_pos (mul_pos hb hf) hp)
  rw [log_div (mul_pos hb hf).ne' hp.ne',log_mul hb.ne' hf.ne',log_div hm.ne' hn.ne'] at h
  unfold fraction
  linarith only [h]

theorem gain (hB : B.Nonempty) (hD : 0<D) (hP : 0<P) (hh : Moves A E B) :
    (A.card:ℝ)*(log B.card - log ((D:ℝ)*P)) ≤
      energy A F.large - energy A F.pulled + (B.card:ℝ)*E := by
  have hp : 0 < (D:ℝ)*P := by positivity
  have h₁ : 1 ≤ (D:ℝ)*P := by exact_mod_cast Nat.mul_pos hD hP
  have hs := sum_le_sum (s:=A) (fun _ h => F.log_fraction hB hD hP h)
  rw [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,sum_sub_distrib,←sum_div,
    ←mul_sum,sum_const,nsmul_eq_mul,mul_one] at hs
  have ht : (B.card:ℝ)*(∑ x∈A, F.fraction A x)/(D*P) ≤ A.card+(B.card:ℝ)*E := by
    rw [div_le_iff₀ hp,add_mul]
    exact (F.fraction_total hB hh).trans (add_le_add_right
      (le_mul_of_one_le_right (by positivity) h₁) _)
  unfold energy
  linarith only [ht,hs]

end Frame

end LocalSize

end ComplexGap

end Directions.Critical
