/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Separate.CGSeparateFinite
public import Profile31.SecondLower.CGSharpScale
public import Profile31.LCMain

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Separate

/-! Optimize the finite tradeoff for the sum and for a balanced
price. The error is measured in units of (log L)^2/L. -/

open Real LocalSize

variable {L l θ b k p e w : ℝ} {A : Finset ℂ} {q : ℂ}

def unitError (L : ℝ) := (log L)^2/L

theorem elementary_lower (hk : 0<k) (he : 0≤e) (hL : 0<L)
    (hl : 64≤log L) (hb : b≤log L) (hw : w*L ≤ k*(log L+1)) (hew : e≤w)
    (h : (k-e)*(1+b-1/L) ≤ e*(L+3*log L)+θ*p) :
    k*(1+b-10*unitError L) ≤ e*L+θ*p := by
  have hx := (mul_le_mul_of_nonneg_right hew hL.le).trans hw
  have hy : e*(1+b+3*log L)≤e*(1+4*log L) :=
    mul_le_mul_of_nonneg_left (by linarith) he
  have hz : e*(1+4*log L)+k*(1/L) ≤ k*(10*unitError L) := by
    have hv := mul_le_mul_of_nonneg_right hx (show 0≤1+4*log L by linarith)
    have hu : (log L+1)*(1+4*log L)+1≤10*(log L)^2 := by nlinarith
    rw [unitError]
    field_simp
    linarith only [hv,mul_le_mul_of_nonneg_left hu hk.le]
  linarith only [h,hy,hz,mul_nonneg he (show 0≤1/L by positivity)]

theorem mismatch_lower (ht : Transcendental ℚ q) (hk : 2≤A.card)
    (hl : 64≤log (log A.card)) :
    (A.card:ℝ)*(log (log A.card)+1-10*unitError (log A.card)) ≤
      (mismatch q A:ℝ)*log A.card := by
  let L := log A.card
  have hL : 0<L := log_pos (by exact_mod_cast (show 1<A.card by omega))
  have hL' : 2≤L := by change 64≤log L at hl;linarith [log_le_sub_one_of_pos hL]
  have hh := free_tradeoff (A:=A) ht hL hL'
  have hp : 0<(A.card:ℝ) := by positivity
  have hc : (mismatch q A:ℝ)=(translate A:ℝ)+dilate A q := Nat.cast_add ..
  change (A.card:ℝ)*(log L+1-10*unitError L) ≤ (mismatch q A:ℝ)*L
  by_cases hw : (mismatch q A:ℝ)*L ≤ (A.card:ℝ)*(log L+1)
  · have hu := elementary_lower (p:=(translate A:ℝ)) (e:=(dilate A q:ℝ)) (θ:=L)
      hp (by positivity) hL hl le_rfl hw
      (by rw [hc];exact le_add_of_nonneg_left (by positivity)) hh
    rw [hc]
    linarith only [hu]
  have hg : 0≤unitError L := by unfold unitError;positivity
  exact (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) hp.le).trans
    (le_of_not_ge hw)

theorem worst_lower (ht : Transcendental ℚ q) (hk : 2≤A.card)
    (hl : 64≤log (log A.card)) (hθ : 0<θ)
    (hb : log θ≤log (log A.card)) (hw : θ*log θ≤log A.card) :
    (A.card:ℝ)*(log θ-10*unitError (log A.card)) ≤
      (worst q A:ℝ)*log A.card := by
  let L := log A.card
  have hL : 0<L := log_pos (by exact_mod_cast (show 1<A.card by omega))
  have hL' : 2≤L := by change 64≤log L at hl;linarith [log_le_sub_one_of_pos hL]
  have hh := free_tradeoff (A:=A) ht hθ hL'
  have hp : 0<(A.card:ℝ) := by positivity
  have he : (dilate A q:ℝ) ≤ worst q A := Nat.cast_le.mpr (le_max_right ..)
  have hv : (translate A:ℝ) ≤ worst q A := Nat.cast_le.mpr (le_max_left ..)
  change (A.card:ℝ)*(log θ-10*unitError L) ≤ (worst q A:ℝ)*L
  by_cases hx : (worst q A:ℝ)*L ≤ (A.card:ℝ)*log θ
  · have hy : θ*translate A ≤ (A.card:ℝ) := by
      apply le_of_mul_le_mul_right _ hL
      calc
        _ ≤ θ*((worst q A:ℝ)*L) := by rw [mul_assoc];gcongr
        _ ≤ θ*((A.card:ℝ)*log θ) := by gcongr
        _ ≤ _ := by rw [mul_left_comm];exact mul_le_mul_of_nonneg_left hw hp.le
    have hz := hx.trans (mul_le_mul_of_nonneg_left
      (show log θ≤log L+1 by change log θ≤log L at hb;linarith) hp.le)
    have hu := elementary_lower (p:=(translate A:ℝ)) (θ:=θ)
      hp (by positivity) hL hl hb hz he hh
    linarith only [hu,hy,mul_le_mul_of_nonneg_right he hL.le]
  have hg : 0≤unitError L := by unfold unitError;positivity
  exact (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) hp.le).trans
    (le_of_not_ge hx)

end Directions.Critical.ComplexGap.Separate
