/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Transverse.CGSharpDRate

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.SharpD

/-! A uniform lower bound with a finite independence hypothesis. -/

open IntermediateField Real Fibres LocalSize

variable {B : Finset ℂ} {d : ℕ} {v : Fin d → ℂ} {q : ℂ}

theorem finite (hd : 1≤d) (hk : 2≤B.card) (hl : 64≤log (log B.card))
    (ha : (d:ℝ)^2≤log B.card) (hq : q≠0)
    (hf : FreeTo q (Sharp.depth (log B.card)+1)) (hv : LinearIndependent ℚ⟮q⟯ v) :
    (B.card:ℝ)*((d:ℝ)*log (log B.card)-log (d.factorial:ℝ)-16*d/log (log B.card)) ≤
      ((missed B q v).card:ℝ)*log B.card := by
  let L := log (B.card:ℝ)
  let l := log L
  have hp : 0<L := log_pos (by exact_mod_cast (show 1<B.card by omega))
  have hl' : 64≤l := hl
  have hx : 0<l := by linarith
  have hb : 0<base L l := by unfold base;positivity
  have hs : 0<1/l := by positivity
  have hu : L≤roof L l := by unfold roof;linarith
  obtain ⟨hθ,hθ'⟩ := scale_bounds hd ha
  change l/2≤scale d l at hθ
  change scale d l≤l at hθ'
  have ht : 0<scale d l := by linarith
  have hw : (d:ℝ)*scale d l+log (d.factorial:ℝ) ≤ (d:ℝ)*log (roof L l) := by
    rw [scale_eq hd,sub_add_cancel]
    exact mul_le_mul_of_nonneg_left (log_le_log hp hu) (Nat.cast_nonneg _)
  obtain ⟨C⟩ := coordinates hv
  obtain ⟨h,hh⟩ := heights (C:=C) hq hf (Nat.lt_succ_self _)
    (good_subset B q v) hs (Sharp.depth_lower hl)
  have hH := height_bound hp hl (add_le_add_right (Sharp.depth_upper hp hl) L)
  have he := count hd hq (rational_independent hv) hh hs.le hb ht hw hH
    ((gap_bound hp hl').trans hθ)
  rw [←scale_eq hd]
  exact rate (Nat.cast_nonneg _) (Nat.cast_nonneg _) hp hl (Nat.one_le_cast.mpr hd)
    ha hθ hθ' he

end Directions.Critical.ComplexGap.SharpD
