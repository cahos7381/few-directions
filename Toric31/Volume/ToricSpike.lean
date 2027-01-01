/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Volume.TSChoose

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Toric

open Label
open scoped Pointwise Topology

variable {d n m N : ℕ} {B : Finset (Grid d)} {i : Fin d}

/-- All intermediate integral steps along the distinguished edge are optional. -/
theorem spike_growth_general (hN : 0<N) (hs : spike i N ⊆ B) (ha : B ⊆ Spike.along i N) :
    Tendsto (fun n : ℕ => ((n • B).card:ℝ)/(n:ℝ)^d) atTop (𝓝 ((N:ℝ)/d.factorial)) := by
  have ht : Tendsto (fun n : ℕ => ((N*(n+d).choose d:ℕ):ℝ)/(n:ℝ)^d)
      atTop (𝓝 ((N:ℝ)/d.factorial)) := by
    simpa only [Nat.cast_mul,←mul_div_assoc,mul_one] using
      (Spike.choose_norm d).const_mul (N:ℝ)
  have hl : Tendsto (fun n : ℕ => ((N*(n+d).choose d:ℕ):ℝ)/(↑(n+N):ℝ)^d)
      atTop (𝓝 ((N:ℝ)/d.factorial)) := by
    have h := ht.div ((Spike.ratio N).pow d) (by simp)
    rw [one_pow,div_one] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    rw [Pi.div_apply,div_div,Nat.cast_add,←mul_pow,mul_div_cancel₀ _ (by positivity)]
  apply (tendsto_add_atTop_iff_nat N).mp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hl (ht.comp (tendsto_add_atTop_nat N))
  · exact fun n => div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (Spike.sandwich hN hs ha n).2) (by positivity)
  exact fun n => div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (Spike.sandwich hN hs ha (n+N)).1) (by positivity)

/-- A single long step of length `N` produces normalized lattice volume `N`. -/
theorem spike_growth (i : Fin d) {N : ℕ} (hN : 0<N) :
    Tendsto (fun n : ℕ => ((n • spike i N).card:ℝ)/(n:ℝ)^d)
      atTop (𝓝 ((N:ℝ)/d.factorial)) :=
  spike_growth_general hN (Subset.refl _) (Spike.spike_sub i N)

end Toric

end ComplexGap


end Directions.Critical
