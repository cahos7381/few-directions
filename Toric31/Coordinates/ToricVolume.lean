/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Volume.TVDimension

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Toric.Volume

open Label Module
open scoped Pointwise Topology

variable {d n m k : ℕ} {B : Finset (Grid d)}
variable {V : Type*} [AddCommGroup V] [Module ℚ V]
variable {A S T : Finset V} {x y v : V} {f h : V →ₗ[ℚ] ℚ}

theorem height_bound (h₀ : 0∈B) (hgen : AddSubgroup.closure (B : Set (Grid d)) = ⊤)
    {κ : ℝ} (ht : Tendsto (fun n : ℕ => ((n • B).card:ℝ)/(n:ℝ)^d) atTop (𝓝 κ)) :
    (B.card:ℝ) ≤ d + κ*d.factorial := by
  have hu : Tendsto (fun n : ℕ => (((n+1) • B).card:ℝ)/(n:ℝ)^d) atTop (𝓝 κ) := by
    have h := ((tendsto_add_atTop_iff_nat 1).mpr ht).mul ((Spike.ratio 1).pow d)
    rw [one_pow,mul_one] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    rw [Nat.cast_add,Nat.cast_one,div_pow,div_mul_div_cancel₀ (by positivity)]
  have hl : ((B.card-d-1+1:ℕ):ℝ)*(1/d.factorial) ≤ κ := by
    apply le_of_tendsto_of_tendsto' ((Spike.choose_norm d).const_mul _) hu
    intro n
    rw [←mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hx : (B.card-d-1+1)*(n+d).choose d ≤ ((n+1) • B).card := by
      rw [add_mul,one_mul,add_comm]
      apply le_trans _ (freiman h₀ hgen n)
      exact Nat.add_le_add_right (Nat.choose_le_choose d (by omega)) _
    exact_mod_cast hx
  rw [←mul_div_assoc,mul_one] at hl
  have he : (B.card:ℝ) ≤ d + ((B.card-d-1+1:ℕ):ℝ) := by exact_mod_cast
    (show B.card ≤ d+(B.card-d-1+1) by omega)
  exact he.trans (add_le_add_right ((div_le_iff₀ (by positivity)).mp hl) _)

end Toric.Volume

end ComplexGap


end Directions.Critical
