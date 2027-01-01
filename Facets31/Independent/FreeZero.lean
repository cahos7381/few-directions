/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Independent.FreeSmall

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

theorem inactive (he : ∀ z∈T,z.2≠0) (hn : ¬Admissible T) (hd : 1≤d) :
    limitAt T d 0 := by
  intro mark
  let u := fun k => leastExcess T k (mark k)
  have hh : Tendsto (fun k : ℕ => value 1 k (u k)) atTop (nhds 0) := by
    have ht := Strip.nonactive he hn mark
    rw [Nat.cast_zero] at ht
    convert ht using 1
    funext k
    unfold value u
    ring
  apply value_decay d u
  intro a ha
  filter_upwards [hh.eventually (gt_mem_nhds ha),hh.eventually (gt_mem_nhds zero_lt_one),
    Strip.scale] with k hk h ht
  have hL := zero_lt_one.trans_le ht.2.1
  have hℓ := zero_lt_one.trans_le ht.2.2.1
  change value 1 k (u k)<1 at h
  rw [value,pow_one,div_lt_iff₀ hℓ,one_mul] at h
  have hb : (u k:ℝ)/k≤1 := by
    apply le_of_mul_le_mul_right _ hL
    rw [one_mul]
    linarith only [h,log_le_sub_one_of_pos hL]
  refine lt_of_le_of_lt ?_ hk
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one (by positivity) hb hd) hL.le) hℓ.le


end Free

end Levels

end ComplexGap

end Directions.Critical
