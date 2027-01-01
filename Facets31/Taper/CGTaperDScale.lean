/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Taper.CGTaperDFinite
public import Profile31.SecondUpper.CGTaperRate

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Explicit widths and height with room for the factorial error. -/

namespace ComplexGap

namespace TaperD

open scoped Topology

open Real

variable {D F L s n : ℝ}

def buffer (D F : ℝ) := 2*D*(2*D+F+1)+2*D+3

def slope (D F L : ℝ) := D*log L-D-F+buffer D F/log L

structure Scale (D F L s n : ℝ) : Prop where
  dim : 1≤D
  fact : 0≤F
  pos : 0<L
  large : 16≤log L
  ample : 2*(D+F)≤log L
  room : 2*buffer D F≤log L
  start : D*log L≤s
  finish : s≤D*log L+1
  low : n*slope D F L≤L
  high : L≤(n+1)*slope D F L

theorem slope_lower (hd : 1≤D) (hf : 0≤F) (hl : 16≤log L) (ha : 2*(D+F)≤log L) :
    log L/2 ≤ slope D F L := by
  have hm := le_mul_of_one_le_left (show 0≤log L by linarith) hd
  have hp : 0≤buffer D F/log L := by
    have : 0<log L := by linarith
    unfold buffer
    positivity
  unfold slope
  linarith

theorem scales (hd : 1≤D) (hf : 0≤F) (hL : 0<L) (hl : 16≤log L)
    (ha : 2*(D+F)≤log L) (hr : 2*buffer D F≤log L) :
    ∃ s n : ℕ, Scale D F L s n := by
  have hz := slope_lower hd hf hl ha
  have hp : 0<slope D F L := by linarith
  have hm : 0<log L := by linarith
  refine ⟨⌈D*log L⌉₊,⌊L/slope D F L⌋₊,
    hd,hf,hL,hl,ha,hr,Nat.le_ceil _,(Nat.ceil_lt_add_one (by positivity)).le,?_,?_⟩
  · exact (le_div_iff₀ hp).mp (Nat.floor_le (by positivity))
  exact (div_le_iff₀ hp).mp (Nat.lt_floor_add_one _).le

namespace Scale

variable (S : Scale D F L s n)

include S

theorem log_pos : 0<log L := by linarith only [S.large]

theorem log_sq : log L≤(log L)^2 := by nlinarith only [S.large]

theorem width : 1≤s :=
  (one_le_mul_of_one_le_of_one_le S.dim (by linarith only [S.large])).trans S.start

theorem lower : log L/2 ≤ slope D F L := slope_lower S.dim S.fact S.large S.ample

theorem upper : slope D F L ≤ D*log L-D/2 := by
  have hu := (div_le_iff₀ S.log_pos).mpr
    (show buffer D F ≤ 1/2*log L by linarith only [S.room])
  unfold slope
  linarith only [hu,S.dim,S.fact]

theorem length : (log L)^2≤n := by
  have hℓ := S.log_pos
  have hd := S.dim
  have hz := S.lower
  have hu : 2*D≤log L := by linarith only [S.ample,S.fact]
  have hb : ((log L)^2+1)*slope D F L≤(log L)^4 := by
    calc
      _ ≤ (2*(log L)^2)*(D*log L) :=
        mul_le_mul (by linarith only [S.log_sq,S.large]) (by linarith only [S.upper,hd])
          (by linarith only [hz,hℓ]) (by positivity)
      _ = (2*D)*(log L)^3 := by ring
      _ ≤ log L*(log L)^3 := mul_le_mul_of_nonneg_right hu (by positivity)
      _ = _ := by ring
  have h := (mul_le_mul_iff_left₀ (by linarith only [hz,hℓ] : 0<slope D F L)).mp
    ((hb.trans (Taper.fourth S.pos S.large)).trans S.high)
  linarith only [h]

theorem height : 1≤n := by linarith only [S.length,S.log_sq,S.large]

theorem short : n≤L := by
  have hl : 1≤slope D F L := by linarith only [S.lower,S.large]
  exact (le_mul_of_one_le_right (by linarith only [S.height]) hl).trans S.low

theorem log_small : log n≤log L :=
  log_le_log (by linarith only [S.height]) S.short

theorem quotient : L/n ≤ slope D F L+D/log L := by
  have hn : 0<n := by linarith only [S.height]
  have hd := S.dim
  have hl := S.log_pos
  have hx : slope D F L≤D/log L*n := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hl]
    calc
      _ ≤ (D*log L)*log L := mul_le_mul_of_nonneg_right
        (by linarith only [S.upper,hd]) hl.le
      _ = D*(log L)^2 := by ring
      _ ≤ D*n := mul_le_mul_of_nonneg_left S.length (by positivity)
  rw [div_le_iff₀ hn]
  linarith only [S.high,hx]

theorem quotient_basic : L/n≤D*log L := by
  have ht : D/log L ≤ D/2 := by
    have hd := S.dim
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num)
      (by linarith only [S.large])
  linarith only [S.quotient,S.upper,ht]

theorem error {w : ℝ} (hw : 0≤w) :
    rate D s n w * L ≤ D*log L-F+(buffer D F+(w+2)*D)/log L := by
  have hs : 0<s := by linarith only [S.width]
  have hn : 0<n := by linarith only [S.height]
  have hl := S.log_pos
  have hd := S.dim
  have h1 : D/s*(L/n) ≤ D := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hs]
    exact mul_le_mul_of_nonneg_left (S.quotient_basic.trans S.start) (by positivity)
  have h2 : L/n^2 ≤ D/log L := by
    rw [div_le_div_iff₀ (by positivity) hl]
    have hq := (div_le_iff₀ hn).mp S.quotient_basic
    calc
      _ ≤ D*log L*n*log L := mul_le_mul_of_nonneg_right hq hl.le
      _ = D*(log L)^2*n := by ring
      _ ≤ D*n*n := by gcongr;exact S.length
      _ = _ := by ring
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0≤w+1 by positivity)
  have hq := S.quotient
  unfold slope at hq
  unfold rate
  simp only [div_eq_mul_inv] at hq h1 h3 ⊢
  linarith only [hq,h1,h3]

end Scale

end TaperD

end ComplexGap

end Directions.Critical
