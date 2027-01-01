/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Separate.CGSeparateIntervals

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Separate

/-! The maximum price satisfies a scalar implicit equation to accuracy
O((log L)^2/L). Its second term follows by elementary inversion. -/

open LocalSize Real

variable {x y z L M b a : ℝ} {q : ℂ} {k : ℕ}

theorem unit_nonneg (hp : 0<L) : 0≤unitError L := by unfold unitError;positivity

theorem unit_small (hp : 0<L) (hl : 64≤log L) :
    64*unitError L ≤ 1/log L := by
  have hh : 0<log L := by linarith
  unfold unitError
  field_simp
  linarith only [Sharp.quartic hp hl,
    mul_le_mul_of_nonneg_right hl (show 0≤(log L)^3 by positivity)]

theorem log_lipschitz (hx : 0<x) (hy : 1≤y) (hz : 0≤z) (h : x≤y+z) :
    log x≤log y+z := by
  have hp : 0<y := by linarith
  have hh := log_le_sub_one_of_pos (show 0<(y+z)/y by positivity)
  rw [log_div (by positivity) hp.ne',add_div,div_self hp.ne'] at hh
  linarith only [hh,div_le_self hz hy,log_le_log hx h]

theorem implicit_bound (hp : 0<L) (hl : 64≤log L) (ha : 0<a)
    (hb : b=log a) (h₁ : a*b≤L) (h₂ : L/a≤b+12*unitError L)
    (h₃ : log L/2≤b) (h₄ : b-10*unitError L≤M) (h₅ : M≤b+20*unitError L) :
    1≤M ∧ log L-32*unitError L ≤ M+log M ∧ M+log M ≤ log L+40*unitError L := by
  have hu := unit_nonneg hp
  have hc := unit_small hp hl
  have ht : 1/log L≤1 := (div_le_one (by linarith)).mpr (by linarith)
  have hn : 1≤b := by linarith
  have hm : 1≤M := by linarith
  have hx := log_lipschitz (div_pos hp ha) hn (by positivity) h₂
  rw [log_div hp.ne' ha.ne',←hb] at hx
  have hy := log_le_log (by positivity : 0<a*b) h₁
  rw [log_mul ha.ne' (by positivity),←hb] at hy
  have hz := log_lipschitz (by linarith : 0<b) hm
    (show 0≤10*unitError L by positivity) (by linarith)
  have hw := log_lipschitz (by linarith : 0<M) hn (by positivity) h₅
  exact ⟨hm,by linarith only [hx,hz,h₄],by linarith only [hy,hw,h₅]⟩

theorem worst_implicit (ht : Transcendental ℚ q) (hk : 2≤k) (hl : 64≤log (log k))
    (mark : Bool) :
    let L := log k
    let M := scaled (worst q) k mark
    1≤M ∧ log L-32*unitError L ≤ M+log M ∧ M+log M ≤ log L+40*unitError L := by
  obtain ⟨n,hn,h₁,h₂,h₃,_,h₄,h₅⟩ := balanced_interval ht hk hl mark
  exact implicit_bound (positive hk) hl (by positivity : 0<(n:ℝ)) rfl h₁ h₂ h₃ h₄ h₅

theorem invert (hp : 0<L) (hl : 64≤log L) (hm : 1≤M)
    (h₁ : log L-32*unitError L ≤ M+log M) (h₂ : M+log M ≤ log L+40*unitError L) :
    let l := log L
    l-log l-1/l≤M ∧ M≤l-log l+(3+2*log l)/l := by
  let l := log L
  have hx : 64≤l := hl
  have hy : 0<l := by linarith
  have hg := log_nonneg (show 1≤l by linarith)
  have hr : 0<M := by linarith
  have hu := unit_nonneg hp
  have hc : 64*unitError L ≤ 1/l := unit_small hp hl
  have he : 1/l≤1 := (div_le_one hy).mpr (by linarith)
  change l-32*unitError L≤M+log M at h₁
  change M+log M≤l+40*unitError L at h₂
  have hv : l-log l-1/l≤M := by
    rcases le_total l M with h|h
    · linarith
    linarith [log_le_log hr h]
  have hm' : l/2≤M := by
    have hc' := (Sharp.cutoff_bounds hx).1
    unfold Sharp.cutoff at hc'
    linarith
  have hd : log l-log M≤2*(1+log l)/l := by
    have h := log_le_sub_one_of_pos (show 0<l/M by positivity)
    rw [log_div hy.ne' hr.ne'] at h
    apply h.trans
    rw [div_sub_one hr.ne',div_le_div_iff₀ hr hy]
    linarith only [mul_le_mul_of_nonneg_right hm' (show 0≤1+log l by positivity),
      mul_le_mul_of_nonneg_right (show l-M≤1+log l by linarith) hy.le]
  refine ⟨hv,?_⟩
  change M≤l-log l+(3+2*log l)/l
  simp only [div_eq_mul_inv] at hc hd ⊢
  linarith only [hc,hd,h₂,hu]

theorem worst_interval (ht : Transcendental ℚ q) (hk : 2≤k) (hl : 64≤log (log k))
    (mark : Bool) :
    let l := log (log k)
    l-log l-1/l≤scaled (worst q) k mark ∧
      scaled (worst q) k mark≤l-log l+(3+2*log l)/l := by
  obtain ⟨hm,h₁,h₂⟩ := worst_implicit ht hk hl mark
  exact invert (positive hk) hl hm h₁ h₂

end Directions.Critical.ComplexGap.Separate
