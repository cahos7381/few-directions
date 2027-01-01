/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.FreeMoving

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Levels

namespace Free

open Real Fibres Label IntermediateField
variable {T : Finset Point} {p z w : Point} {A : Finset ℂ}
variable {d r k : ℕ} {q : Fin d → ℂ} {v : Fin r → ℂ}

open GrowthTypes
variable {b : Bool} {s : ℕ} {C : ℝ} {u : ℕ → ℕ}

def limitAt (T : Finset Point) (d r : ℕ) :=
  ∀ mark : ℕ → Bool, Tendsto (fun k : ℕ => value d k (leastExcess T k (mark k)))
    atTop (nhds (cost d r))

theorem value_nonneg (d : ℕ) (u : ℕ → ℕ) :
    ∀ᶠ k : ℕ in atTop, 0 ≤ value d k (u k) := by
  filter_upwards [Strip.scale] with k hh
  have hl := zero_lt_one.trans_le hh.2.1
  have hℓ := zero_lt_one.trans_le hh.2.2.1
  unfold value
  positivity

theorem iterate_le (b : Bool) :
    ∀ᶠ k : ℕ in atTop, factor b k ≤ 4*log (log k) := by
  filter_upwards [Strip.scale] with k hh
  obtain ⟨_,hl,hℓ,_,hw,_⟩ := hh
  have hp := zero_lt_one.trans_le hl
  have he := log_le_log (zero_lt_one.trans_le (one_W k)) hw
  rw [log_mul (by norm_num) hp.ne'] at he
  cases b <;> simp only [factor, Bool.false_eq_true, ↓reduceIte] <;>
    linarith only [he,hℓ,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]

theorem majorant (hl : Law T s b) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ k : ℕ in atTop, ∀ mark : Bool,
      ((leastExcess T k mark:ℝ)/k)^s * W k ≤ C*factor b k := by
  obtain ⟨C,hC,hu⟩ := hl.upper
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop 2] with k hk mark
  obtain ⟨A,h₀,h₁,hA,he⟩ := hu k hk
  have hh := (Nat.cast_le (α:=ℝ)).mpr (minimum_le hA h₀ h₁ T mark)
  rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hh s)
    (zero_le_one.trans (one_W k))).trans ?_
  simpa only [mul_right_comm C ((k:ℝ)^s)] using he

theorem tiny (hc : 0<C)
    (hu : ∀ᶠ k : ℕ in atTop, ((u k:ℝ)/k)^s * W k ≤ C*factor b k)
    {ε : ℝ} (he : 0<ε) : ∀ᶠ k : ℕ in atTop, (u k:ℝ)/k<ε := by
  filter_upwards [hu,scale_small 1 (C/ε^s) (by positivity) b] with k hk hh
  rw [pow_one,div_mul_eq_mul_div,div_lt_iff₀ (by positivity),mul_comm (W k)] at hh
  exact lt_of_pow_lt_pow_left₀ s he.le
    (lt_of_mul_lt_mul_right (hk.trans_lt hh) (zero_le_one.trans (one_W k)))


end Free

end Levels

end ComplexGap

end Directions.Critical
