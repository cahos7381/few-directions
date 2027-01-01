/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Repeated.ObserverSlots

/-!
# Turning two outer contacts into a marked one-sided strip
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Angles.Repeated

open Wiring Rank.Projection

variable {P : Finset ℂ} {M t i j k a R m : ℕ} {x y u v w : ℂ}

theorem tilt_weak (hi : i ≤ j) (hj : j < (slopeSet P).card) : tilt P i ≤ tilt P j := by
  rcases hi.eq_or_lt with rfl|hi
  · exact le_rfl
  exact (tilt_strict hi hj).le

theorem right_side (hm : 0 < M) (hl : i+M < t) (hr : t+M < j)
    (hj : j < (slopeSet P).card) (hk : t ≤ k) (hk' : k ≤ t+M) :
    0 < width P M true t ∧
    |tilt P k - tilt P t| ≤ 4 * width P M true t ∧
    1 * (tilt P i - tilt P t) < 0 ∧
    4 * width P M true t ≤ 1 * (tilt P j - tilt P t) := by
  have h₀ := tilt_strict (show t < t+M by omega) (hr.trans hj)
  have h₁ := tilt_strict (show i < t by omega) (show t < (slopeSet P).card by omega)
  have h₂ := tilt_weak hk (show k < (slopeSet P).card by omega)
  have h₃ := tilt_weak hk' (hr.trans hj)
  have h₄ := tilt_strict hr hj
  simp only [width,ite_true,abs_of_pos (sub_pos.mpr h₀),abs_of_nonneg (sub_nonneg.mpr h₂)]
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem left_side (hm : 0 < M) (hl : i+M < t) (hr : t+M < j)
    (hj : j < (slopeSet P).card) (hk : k ≤ t) (hk' : t ≤ k+M) :
    0 < width P M false t ∧
    |tilt P k - tilt P t| ≤ 4 * width P M false t ∧
    (-1) * (tilt P j - tilt P t) < 0 ∧
    4 * width P M false t ≤ (-1) * (tilt P i - tilt P t) := by
  have h₀ := tilt_strict (show t-M < t by omega) (show t < (slopeSet P).card by omega)
  have h₁ := tilt_strict (show i < t-M by omega) (show t-M < (slopeSet P).card by omega)
  have h₂ := tilt_weak hk (show t < (slopeSet P).card by omega)
  have h₃ := tilt_weak (show t-M ≤ k by omega) (show k < (slopeSet P).card by omega)
  have h₄ := tilt_strict (show t < j by omega) hj
  simp only [width,Bool.false_eq_true,ite_false,abs_of_neg (sub_neg.mpr h₀),
    abs_of_nonpos (sub_nonpos.mpr h₂)]
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

structure Partner (P : Finset ℂ) (x y v : ℂ) : Prop where
  pair : (v,y) ∈ P.offDiag
  short : reach x v ≤ reach x y
  near : reach v y ≤ 2 * reach x y
  pos : 0 < v.re - y.re
  dist : reach x y < 2 * (v.re - y.re)

theorem mark_of_posts {c : ℤ} (hc : Rank.Projection.Clean P) (hj : Raw.valid P c)
    (he : (x,y) ∈ P.offDiag) (ht : label P (x,y) = Raw.column P c)
    (hu : Partner P x y u) (hv : Partner P x y v) (hw : Partner P x y w)
    (hd : x ≠ u) (hm : 0 < m) (hM : 0 < a*R*m)
    (h₁ : tick P v y + a*R*m < label P (x,y))
    (h₂ : label P (x,y) + a*R*m < tick P w y)
    (hn : Close (a*R*m) (label P (x,y)) (tick P u y))
    (h₃ : |OneSide.slot P (label P (x,y)) v - OneSide.slot P (label P (x,y)) x| ≤
      (↑(a*(a*R*m):ℕ):ℤ))
    (h₄ : |OneSide.slot P (label P (x,y)) w - OneSide.slot P (label P (x,y)) x| ≤
      (↑(a*(a*R*m):ℕ):ℤ)) :
    Mark P a R m (x,y) u := by
  have hwb : tick P w y < (slopeSet P).card := Angles.label_bound (e:=(w,y)) hw.pair
  rcases le_total (label P (x,y)) (tick P u y) with h|h
  · obtain ⟨h₀,h₅,h₆,h₇⟩ := right_side hM h₁ h₂ hwb h hn.2
    exact from_contacts hc hj ht hm (s:=true) (v:=v) (w:=w) (τ:=1) (θ:=1)
      ⟨by norm_num,by norm_num,he,hu.pair,hv.pair,hw.pair,hd,h₀,hu.short,hu.near,
        h₅,h₆,h₇,by simpa only [one_mul] using hv.pos,by simpa only [one_mul] using hw.dist,h₃,h₄⟩
  obtain ⟨h₀,h₅,h₆,h₇⟩ := left_side hM h₁ h₂ hwb h hn.1
  exact from_contacts hc hj ht hm (s:=false) (v:=w) (w:=v) (τ:=1) (θ:=-1)
    ⟨by norm_num,by norm_num,he,hu.pair,hw.pair,hv.pair,hd,h₀,hu.short,hu.near,
      h₅,h₆,h₇,by simpa only [one_mul] using hw.pos,by simpa only [one_mul] using hv.dist,h₄,h₃⟩

end Directions.BandGap.Lift.Angles.Repeated
