/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Taper.CGTaperD

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! An adaptive width for dimensions up to the square root of the logarithm. -/

namespace ComplexGap

namespace TaperD

open scoped Topology

open Real

variable {D F L s n : ℝ}

def target (D F L : ℝ) := D*log L-D-F+14*D/log L

structure Adaptive (D F L s n : ℝ) : Prop where
  dim : 1≤D
  fact : 0≤F
  pos : 0<L
  large : 32≤log L
  ample : D^2≤L
  room : F≤D*(log L/2)
  start : target D F L+D≤s
  finish : s≤target D F L+D+1
  low : n*target D F L≤L
  high : L≤(n+1)*target D F L

theorem target_lower (hd : 1≤D) (hl : 32≤log L) (hr : F≤D*(log L/2)) :
    D*log L/3 ≤ target D F L := by
  have hp : 0<log L := by linarith
  unfold target
  linarith only [hr,mul_le_mul_of_nonneg_left hl (show 0≤D by positivity),
    show 0<14*D/log L by positivity,hd]

theorem adaptive (hd : 1≤D) (hf : 0≤F) (hL : 0<L) (hl : 32≤log L)
    (ha : D^2≤L) (hr : F≤D*(log L/2)) :
    ∃ s n : ℕ, Adaptive D F L s n := by
  have hz := target_lower hd hl hr
  have hm : 0<log L := by linarith
  have hp : 0<target D F L := lt_of_lt_of_le (by positivity) hz
  refine ⟨⌈target D F L+D⌉₊,⌊L/target D F L⌋₊,
    hd,hf,hL,hl,ha,hr,Nat.le_ceil _,(Nat.ceil_lt_add_one (by positivity)).le,?_,?_⟩
  · exact (le_div_iff₀ hp).mp (Nat.floor_le (by positivity))
  exact (div_le_iff₀ hp).mp (Nat.lt_floor_add_one _).le

namespace Adaptive

variable (S : Adaptive D F L s n)

include S

theorem log_pos : 0<log L := by linarith only [S.large]

theorem log_sq : log L≤(log L)^2 := by nlinarith only [S.large]

theorem lower : D*log L/3 ≤ target D F L := target_lower S.dim S.large S.room

theorem min_target : 1≤target D F L :=
  (show 1≤D*log L/3 by
    linarith only [le_mul_of_one_le_left S.log_pos.le S.dim,S.large]).trans S.lower

theorem width : 1≤s := by linarith only [S.min_target,S.dim,S.start]

theorem upper : target D F L ≤ D*log L := by
  have hu : 14*D/log L ≤ D := by
    rw [div_le_iff₀ S.log_pos]
    have hd := S.dim
    linarith only [mul_le_mul_of_nonneg_left S.large (show 0≤D by positivity),hd]
  unfold target
  linarith only [hu,S.fact]

theorem length : (log L)^2≤n := by
  have hℓ := S.log_pos
  have hd := S.dim
  have hz := S.min_target
  have hs := Real.sqrt_pos_of_pos S.pos
  have h4 := Taper.fourth hs (by rw [log_sqrt S.pos.le];linarith only [S.large])
  rw [log_sqrt S.pos.le] at h4
  have h3 : 2*(log L)^3≤√L := by
    have h := mul_le_mul_of_nonneg_left S.large (by positivity : 0≤(log L)^3)
    linarith only [h,h4]
  have hb : ((log L)^2+1)*target D F L ≤ L := by
    calc
      _ ≤ (2*(log L)^2)*(D*log L) :=
        mul_le_mul (by linarith only [S.log_sq,S.large]) S.upper
          (by linarith only [hz]) (by positivity)
      _ = D*(2*(log L)^3) := by ring
      _ ≤ √L*√L := mul_le_mul ((Real.le_sqrt (by positivity) S.pos.le).mpr S.ample) h3
        (by positivity) hs.le
      _ = _ := Real.mul_self_sqrt S.pos.le
  have h := (mul_le_mul_iff_left₀ (by linarith only [hz] : 0<target D F L)).mp
    (hb.trans S.high)
  linarith only [h]

theorem height : 1≤n := by linarith only [S.length,S.log_sq,S.large]

theorem short : n≤L :=
  (le_mul_of_one_le_right (by linarith only [S.height]) S.min_target).trans S.low

theorem log_small : log n≤log L :=
  log_le_log (by linarith only [S.height]) S.short

theorem quotient : L/n ≤ target D F L+D/log L := by
  have hn : 0<n := by linarith only [S.height]
  have hd := S.dim
  have hl := S.log_pos
  have hx : target D F L≤D/log L*n := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hl]
    calc
      _ ≤ (D*log L)*log L := mul_le_mul_of_nonneg_right
        (by linarith only [S.upper,hd]) hl.le
      _ = D*(log L)^2 := by ring
      _ ≤ D*n := mul_le_mul_of_nonneg_left S.length (by positivity)
  rw [div_le_iff₀ hn]
  linarith only [S.high,hx]

theorem high_quotient : L/n≤D*log L := by
  have hd := S.dim
  have h : 15*D/log L ≤ D := by
    rw [div_le_iff₀ S.log_pos]
    linarith only [mul_le_mul_of_nonneg_left S.large (by positivity : 0≤D),hd]
  have hq := S.quotient
  unfold target at hq
  simp only [div_eq_mul_inv] at h hq ⊢
  linarith only [h,hq,S.fact]

theorem quotient_basic : L/n≤s := by
  have ht : D/log L ≤ D := div_le_self (by linarith only [S.dim]) (by linarith only [S.large])
  linarith only [S.quotient,S.start,ht]

theorem error {w : ℝ} (hw : 0≤w) :
    rate D s n w * L ≤ D*log L-F+((w+16)*D)/log L := by
  have hs : 0<s := by linarith only [S.width]
  have hn : 0<n := by linarith only [S.height]
  have hl := S.log_pos
  have hd := S.dim
  have h1 : D/s*(L/n) ≤ D := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hs]
    exact mul_le_mul_of_nonneg_left S.quotient_basic (by positivity)
  have h2 : L/n^2 ≤ D/log L := by
    rw [div_le_div_iff₀ (by positivity) hl]
    have hq := (div_le_iff₀ hn).mp S.high_quotient
    calc
      _ ≤ D*log L*n*log L := mul_le_mul_of_nonneg_right hq hl.le
      _ = D*(log L)^2*n := by ring
      _ ≤ D*n*n := by gcongr;exact S.length
      _ = _ := by ring
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0≤w+1 by positivity)
  have hq := S.quotient
  unfold target at hq
  unfold rate
  simp only [div_eq_mul_inv] at hq h1 h3 ⊢
  linarith only [hq,h1,h3]

end Adaptive

end TaperD

end ComplexGap

end Directions.Critical
