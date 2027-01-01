/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Angular.SmoothInput
public import Power31.Angular.SmoothOscillation
public import Power31.Angular.NormalizeTable

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Polar

open Real

open Table

/-- The quantitative angular estimate. -/
theorem smooth_control : SmoothControl := by
  intro H ρ hH hρ hρ'
  let r := ρ/2^64
  have hr : 0 < r := by unfold r;positivity
  have hr' : r < 1 := by unfold r;linarith only [hρ']
  obtain ⟨l,hl⟩ := disc_small hr
  let δ := min r (min (r*discount l/200) ((1/40)/moveCost l H))
  have hd : 0 < δ := lt_min hr (lt_min
    (div_pos (mul_pos hr (disc_pos _)) (by norm_num))
    (div_pos (by norm_num) (moveCost_pos _ hH)))
  let C := 16*shiftCost l H ρ + 1
  have hC : 0 < C := by have := shiftCost_pos l hH hρ;unfold C;positivity
  obtain ⟨N,hN⟩ := exists_nat_ge (1/r)
  refine ⟨δ,C,max N 10,hd,hC,?_⟩
  intro T a n hn hs hf he
  have hn' : 10 ≤ n := (le_max_right ..).trans hn
  have hN' : 1 ≤ r*n := by
    rw [mul_comm,←div_le_iff₀ hr]
    exact hN.trans (Nat.cast_le.mpr ((le_max_left ..).trans hn))
  have hflat := hf.trans (min_le_left ..)
  have hspan := flat_pos_span T.mono hs.pos (hflat.trans_lt hr')
  let S := T.normalise a n
  have hsn : S.Normal a n := by
    constructor
    · rw [show S.f a = rel T.f a n (T.f a) by rfl,rel,sub_self,zero_div]
    rw [show S.f (a+n) = rel T.f a n (T.f (a+n)) by rfl,rel,div_self (sub_pos.mpr hspan).ne']
  have h₁ : 200*S.E a n ≤ r*discount l := by
    have hu : T.E a n ≤ r*discount l/200 := he.trans
      ((min_le_right ..).trans (min_le_left ..))
    change 200*T.E a n ≤ _
    linarith only [hu]
  have h₂ : moveCost l H * S.E a n ≤ 1/40 := by
    rw [mul_comm,←le_div_iff₀ (moveCost_pos _ hH)]
    exact he.trans ((min_le_right ..).trans (min_le_right ..))
  have h₃ : flat S.f a n ≤ r := (normalise_flat hspan a n).le.trans hflat
  refine ⟨smooth S.f a n ρ,smooth_range S.f a n hρ,?_,?_⟩
  · intro s d h₀ h₀' h₄ h₅
    have hu := (normalise_sample hs).oscillation hsn hρ hρ' hN' hn'
      h₃ hl.le h₁ h₂ h₀ h₀' h₄ h₅
    rwa [normalise_E,normalise_flat hspan] at hu
  intro b m i hb h₀ h₄ h₅ h₆
  have hu := smooth_rank S.mono hb hρ h₀ h₄
    (show S.f b < S.f i - ρ from h₅) (show S.f i + ρ < S.f (b+m) from h₆)
  have hw : flat S.f b m = flat T.f b m := normalise_flat hspan b m
  rw [hw] at hu
  exact hu.trans (add_le_add le_rfl ((T.atom_error hs.valid (by omega)).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (T.E_nonneg ..))))

end Directions.BandGap.Lift.Polar
