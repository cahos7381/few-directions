/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Scales.TransferOrd

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Polar

open Real

/-!
# Comparison of physical widths and genuine ordinal gaps
-/

open Wiring Angles Rank.Wild.Drawing

variable {P X Y : Finset ℂ} {A C B D m q x y i j d h H k M N u v w b r s T S J a : ℕ}
  {G E : Finset ℕ} {F Λ : ℝ} {Z : Table} {f : ℕ → ℝ}


def frame (A a H k : ℕ) := max (3*A*H) (1000000*A*a*k)

def factor (A a : ℕ) := 3000000*A*A*a

theorem frame_pos (ha : 0 < a) (hA : 0 < A) (hk : 0 < k) (H : ℕ) :
    0 < frame A a H k :=
  lt_of_lt_of_le (by positivity : 0 < 1000000*A*a*k) (le_max_right ..)

theorem factor_pos (ha : 0 < a) (hA : 0 < A) : 0 < factor A a := by
  unfold factor
  positivity

theorem ordinal_cover (ht : 0 < T) (hh : 0 < h) (A N : ℕ) :
    A*N*(2*h*T+1) ≤ 3*A*h*(N*T) := by
  have hh' := Nat.mul_pos hh ht
  calc
    _ ≤ A*N*(3*(h*T)) := Nat.mul_le_mul_left _ (by rw [mul_assoc];omega)
    _ = _ := by ring

theorem ordinal_radius (h₁ : 0 < w) (h₂ : w ≤ 2*(1000000*A*a*k*(N*T))) :
    A*(w+1) ≤ N*(factor A a*k*T) := by
  calc
    _ ≤ A*(3*(1000000*A*a*k*(N*T))) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by unfold factor;ring

theorem widen (ht : 0 < T) {z : ℕ} (hc : Close h z d) (hj : Close (h*T) z j) :
    Close (2*h*T) j d := by
  have h₁ := Nat.le_mul_of_pos_right h ht
  rw [mul_assoc]
  exact ⟨by unfold Close at *;omega,by unfold Close at *;omega⟩

theorem gain_small {U W L : ℝ} (hU : 0 ≤ U) (hL : 0 < L)
    (hF : 1 ≤ F) (ha : F ≤ a) (hA : 0 < A) (hk : 0 < k) (hh : 0 < h)
    (hm : 0 < m) (hv : v ≤ 2*(3*A*h*m)) (hw : 1000000*A*a*k*m ≤ w)
    (hd : U ≤ 24*v*L) (hi : (h:ℝ)*W ≤ 64*(F*k*4)*U) :
    24*W < w*L := by
  have hp : (0:ℝ) < h := by exact_mod_cast hh
  have ha' : (0:ℝ) < a := by linarith
  have hv' : (v:ℝ) ≤ 2*(3*A*h*m) := by exact_mod_cast hv
  have hw' : 1000000*(A:ℝ)*a*k*m ≤ w := by exact_mod_cast hw
  have hu : U ≤ 144*A*h*m*L := by
    linarith only [hd,mul_le_mul_of_nonneg_right hv' hL.le]
  have hw₁ : (h:ℝ)*W ≤ 64*((a:ℝ)*k*4)*(144*A*h*m*L) := by
    refine hi.trans ?_
    have h₀ : 0 ≤ F := by linarith
    gcongr
  have hw₂ : W ≤ 36864*A*a*k*m*L := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [hw₁]
  have hh₀ : (0:ℝ) < A*a*k*m*L := by positivity
  linarith only [hw₂,mul_le_mul_of_nonneg_right hw' hL.le,hh₀]

theorem Table.On.compare_width (hz : Z.On P C)
    (hc : Comparable Z.M Z.N A (Z.label P) x) (hs : SafePath Z.M b r s Z.f x)
    (hb : 0 < b) (hr : r ≤ s) (ht : 0 < T) (hv : 2^r*b=Z.N*T)
    (htop : frame A a H k*(Z.N*T) ≤ 2^s*b)
    (hF : 1 ≤ F) (ha : F ≤ a) (hA : 0 < A) (hk : 0 < k)
    (hh : 0 < h) (hH : h ≤ H)
    (hd : d < (slopeSet P).card) (hclose : Close (2*h*T) (Z.label P x) d)
    (hi : i < (slopeSet P).card)
    (hsmall : (h:ℝ) * |Wiring.tilt P i - Z.f x| ≤ 64*(F*k*4)*|Wiring.tilt P d-Z.f x|) :
    Close (factor A a*k*T) (Z.label P x) i := by
  have ha' : 0 < a := by
    exact_mod_cast (show (0:ℝ) < a by linarith)
  have hnear : 3*A*h ≤ frame A a H k :=
    (Nat.mul_le_mul_left _ hH).trans (le_max_left ..)
  have hfar : 1000000*A*a*k ≤ frame A a H k := le_max_right ..
  have scale (L : ℕ) (hL : 0 < L) (hc : L ≤ frame A a H k) :=
    hs.scale Z.mono hb hr (show 2^r*b ≤ L*(Z.N*T) by
      rw [hv];exact Nat.le_mul_of_pos_left _ hL)
      ((Nat.mul_le_mul_right _ hc).trans htop)
  obtain ⟨v,hv₁,hv₂,hv'⟩ := scale _ (by positivity : 0 < 3*A*h) hnear
  obtain ⟨w,hw₁,hw₂,hw'⟩ := scale _ (by positivity : 0 < 1000000*A*a*k) hfar
  have hnt := Nat.mul_pos Z.N_pos ht
  have hwp : 0 < w :=
    lt_of_lt_of_le (Nat.mul_pos (by positivity) hnt) hw₁
  have hd' := hz.ordinal_inside hc hv' hd hclose ((ordinal_cover ht hh A Z.N).trans hv₁)
  have hi' := gain_small (abs_nonneg _) (hs.rate_pos hr) hF ha hA hk hh hnt hv₂ hw₁ hd' hsmall
  exact hz.ordinal_outside hc hw' hi (ordinal_radius hwp hw₂) hi'

theorem Table.On.enough_lines (hz : Z.On P C)
    (hc : Comparable Z.M Z.N A (Z.label P) x) (hx : x < Z.M)
    (h : A*(H*T) ≤ Z.small) (hA : 0 < A) : H*T ≤ (lines P).card := by
  have hcount := hc.upper 0 (Z.M-1) (by omega) (by omega) (by omega)
  have ht := hz.index (Z.M-1)
  have hs : (slopeSet P).card ≤ (lines P).card := by
    rw [card_lines]
    exact card_image_le
  have hlabel : Z.label P (Z.M-1)-Z.label P 0+1 ≤ (lines P).card := by omega
  rw [show Z.M-1-0+1 = Z.M by omega] at hcount
  have h₁ := hcount.trans (Nat.mul_le_mul_left _ hlabel)
  rw [Z.card_M,mul_comm A Z.N,mul_assoc] at h₁
  exact Nat.le_of_mul_le_mul_left (h.trans (Nat.le_of_mul_le_mul_left h₁ Z.N_pos)) hA

end Directions.BandGap.Lift.Polar
