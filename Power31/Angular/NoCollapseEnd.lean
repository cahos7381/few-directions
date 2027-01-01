/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Angular.DistantShells

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Polar

open Real

/-- No fixed fraction of a sufficiently uniform sample can occupy an
arbitrarily small fraction of its central physical span. The conclusion
also covers subintervals which meet either endpoint of the sample. -/
theorem no_collapse : NoCollapse := by
  intro H η hH hη
  let K := shellCost H
  have hK : 1 ≤ K := shellCost_one hH
  have hK' : 0 < K := zero_lt_one.trans_le hK
  let α := η/8
  have hα : 0 < α := by unfold α;positivity
  obtain ⟨J,hJ⟩ := exists_nat_gt (K/α)
  rw [div_lt_iff₀ hα] at hJ
  let β := α/(↑(2*J+1:ℕ):ℝ)
  have hb : 0 < β := by unfold β;positivity
  obtain ⟨L,hL⟩ := exists_nat_gt (K/β)
  rw [div_lt_iff₀ hb] at hL
  let θ := β/K^(leap L)
  have hp : 0 < θ := by unfold θ;positivity
  have hβ : θ*K^(leap L) ≤ β := (div_mul_cancel₀ _ (by positivity : K^(leap L) ≠ 0)).le
  have ht : θ ≤ β := (le_mul_of_one_le_right hp.le (one_le_pow₀ hK)).trans hβ
  let δ := min (θ/K) (α/2)
  have hd : 0 < δ := lt_min (by positivity) (by positivity)
  have hd' : δ < α := (min_le_right _ _).trans_lt (by linarith only [hα])
  obtain ⟨N,hN⟩ := exists_nat_ge (1/β)
  refine ⟨shrink L,δ,N,shrink_pos L,hd,?_⟩
  intro T a n hn hs hf he i j hi _ hj hη'
  have he' : K*T.E a n ≤ θ := by
    rw [mul_comm,←le_div_iff₀ hK']
    exact he.trans (min_le_left ..)
  have h₀ : Transfers T a n K θ := hs.transfers hp he'
  have h₁ : 8*α*n ≤ (j:ℝ)-i := by unfold α;linarith only [hη']
  have h₂ : 1 ≤ β*n := by
    rw [mul_comm,←div_le_iff₀ hb]
    exact hN.trans (Nat.cast_le.mpr hn)
  have h₃ := h₀.seed hK'.le hs.pos hα hJ (β:=β) rfl ht h₂ hf hd' hi hj h₁
  exact h₃.noncollapse h₀ hK hp hL hβ (by omega) (by omega) (by omega)

end Directions.BandGap.Lift.Polar
