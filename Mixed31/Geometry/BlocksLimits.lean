/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.Geometry.BlocksScale

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Label

namespace Blocks

open Fibres Real Label.General
open scoped Pointwise Topology
variable {d k e m M H N J : ℕ}
variable {B U W : Finset (Grid d)} {A : Finset ℂ}
variable {α β ρ y c κ t a b p D X C Y Z : ℝ}

def scale (d : ℕ) (α : ℝ) (k : ℕ) : ℝ := (log k/α)^((d:ℝ)⁻¹)

def blocks (d : ℕ) (α t : ℝ) (k : ℕ) : ℕ := ⌈t*scale d α k⌉₊

theorem scale_top (hd : 0 < d) (ha : 0 < α) : Tendsto (scale d α) atTop atTop :=
  (tendsto_rpow_atTop (by positivity : 0 < (d:ℝ)⁻¹)).comp
    ((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const ha)

theorem scale_pow (hd : 0 < d) (ha : 0 < α) (hk : 1 < k) :
    (scale d α k)^d = log k / α :=
  rpow_inv_natCast_pow (div_nonneg (log_nonneg (by exact_mod_cast hk.le)) ha.le) hd.ne'

theorem scale_pos (d : ℕ) (ha : 0 < α) (hk : 1 < k) : 0 < scale d α k :=
  rpow_pos_of_pos (div_pos (log_pos (by exact_mod_cast hk)) ha) _

theorem blocks_pos (ht : 0 < t) (hx : 0 < scale d α k) : 0 < blocks d α t k :=
  Nat.ceil_pos.mpr (mul_pos ht hx)

theorem blocks_limit (hd : 0 < d) (ha : 0 < α) (ht : 0 < t) :
    Tendsto (fun k => (blocks d α t k:ℝ) / scale d α k) atTop (𝓝 t) :=
  (tendsto_nat_ceil_mul_div_atTop ht.le).comp (scale_top hd ha)

theorem blocks_top (hd : 0 < d) (ha : 0 < α) (ht : 0 < t) :
    Tendsto (fun k => (blocks d α t k:ℝ)) atTop atTop :=
  tendsto_atTop_mono (fun _ => Nat.le_ceil _) ((scale_top hd ha).const_mul_atTop ht)

/-- The first-order enlargement cost of the outer box. -/
theorem swell_limits (hd : 0 < d) (ha : 0 < α) (hM : 0 < M) (ht : 0 < t) :
    Tendsto (fun k => swell d (blocks d α t k) M) atTop (𝓝 1) ∧
    Tendsto (fun k => scale d α k*(swell d (blocks d α t k) M-1)) atTop (𝓝 (d/(t*M))) := by
  let z := fun k => 1 / ((blocks d α t k:ℝ)*M)
  have hq := (blocks_limit hd ha ht).mul_const (M:ℝ)
  have hxz : Tendsto (fun k => scale d α k * z k) atTop (𝓝 (1/(t*M))) := by
    refine (tendsto_const_nhds.div hq (by positivity)).congr' ?_
    filter_upwards [eventually_gt_atTop 1] with k hk
    have hx := scale_pos d ha hk
    have hm := blocks_pos ht hx
    change 1 / (((blocks d α t k:ℝ) / scale d α k)*M) = scale d α k * (1 / ((blocks d α t k:ℝ)*M))
    field_simp
  have hz : Tendsto z atTop (𝓝 0) := by
    refine (hxz.div_atTop (scale_top hd ha)).congr' ?_
    filter_upwards [eventually_gt_atTop 1] with k hk
    exact mul_div_cancel_left₀ _ (scale_pos d ha hk).ne'
  have hs (n : ℕ) : Tendsto (fun k => swell n (blocks d α t k) M) atTop (𝓝 1) := by
    simpa only [add_zero, one_pow, z, swell] using ((tendsto_const_nhds (x := (1:ℝ))).add hz).pow n
  refine ⟨hs d, ?_⟩
  suffices ∀ n : ℕ, Tendsto (fun k => scale d α k*(swell n (blocks d α t k) M-1))
      atTop (𝓝 (n/(t*M))) from this d
  intro n
  induction n with
  | zero => simp [swell]
  | succ n ih =>
    have hh := ih.add ((hs n).mul hxz)
    rw [one_mul, ← add_div, ← Nat.cast_succ] at hh
    refine hh.congr fun k => ?_
    unfold swell z
    ring



end Blocks

end Label

end ComplexGap

end Directions.Critical
