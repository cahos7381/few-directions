/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.SecondLower.CGSharpRate

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Sharp

/-! A second-order lower bound with an explicit vanishing error
for the common-multiplier pair. -/

open Real Fibres Taper

variable {B : Finset ℂ} {q : ℂ} {ε : ℝ}

theorem finite (hq : q≠0) (hk : 2≤B.card) (hl : 64≤log (log B.card))
    (hf : FreeTo q (depth (log B.card)+1)) :
    (B.card:ℝ)*(log (log B.card)-loss (log (log B.card))) ≤
      ((Taper.missed B q).card:ℝ)*log B.card := by
  let L := log (B.card:ℝ)
  let l := log L
  have hp : 0<L := log_pos (by exact_mod_cast (show 1<B.card by omega))
  have hx : 0<l := by unfold l;exact lt_of_lt_of_le (by norm_num) hl
  let H := L+log ((depth L:ℝ)+1)
  have hh : H ≤ L+3*l := add_le_add_right (depth_upper hp hl) _
  have hs : 0<1/l := by positivity
  have hv : 1/l ≤ 1 := (div_le_one hx).mpr (by change 64≤l at hl;linarith)
  have hw : 1≤ceiling L l := by unfold ceiling;change 64≤l at hl;linarith
  have hu : H+1/l+1≤ceiling L l := by unfold ceiling;change 64≤l at hl;linarith
  have hX : good B q⊆B := filter_subset ..
  obtain ⟨h,hh'⟩ := heights hq hf (Nat.lt_succ_self _) hX hs (depth_lower hl)
  obtain ⟨hc,hc'⟩ := reserve_bounds hp hl
  exact rate (Nat.cast_nonneg _) (Nat.cast_nonneg _) hp hl hh
    (count hq hh' hs.le (cutoff_pos hl) hc hc' hw hu)

theorem pair (hs : Transcendental ℚ q) (hk : 2≤B.card) (hl : 64≤log (log B.card)) :
    (B.card:ℝ)*(log (log B.card)-loss (log (log B.card))) ≤
      ((B.filter (fun x => q*x∉B ∨ q*x+1∉B)).card:ℝ)*log B.card :=
  finite (q:=q) (fun h => hs (h.symm ▸ isAlgebraic_zero)) hk hl (of_transcendental hs _)

theorem loss_small (he : 0<ε) :
    ∀ᶠ k : ℕ in atTop, loss (log (log k)) ≤ ε := by
  have h : Tendsto (fun k : ℕ => log (log (k:ℝ))) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hs : Tendsto (fun x : ℝ => log x/x) atTop (nhds 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have ht : Tendsto (fun x : ℝ => 7/x) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hu : Tendsto loss atTop (nhds 0) := by
    unfold loss
    simpa only [add_div,mul_div_assoc,mul_zero,zero_add] using (hs.const_mul 6).add ht
  exact (hu.comp h).eventually (ge_mem_nhds he)

end Directions.Critical.ComplexGap.Sharp
