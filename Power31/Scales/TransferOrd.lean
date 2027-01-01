/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Scales.TransferSpan
public import Power31.Angular.AngularInterface

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Polar

open Real

/-!
# The full ordinal list can be used at an observer alone
-/

open Wiring Angles Rank.Wild.Drawing

variable {P X Y : Finset ℂ} {A C B D m q x y i j d h H k M N u v w b r s T S J a : ℕ}
  {G E : Finset ℕ} {F Λ : ℝ} {Z : Table} {f : ℕ → ℝ}


theorem Table.On.tilt_le (hz : Z.On P C) (hd : d < (slopeSet P).card)
    (h : Z.label P x ≤ d) : Z.f x ≤ Wiring.tilt P d := by
  rw [←hz.tilt]
  rcases h.eq_or_lt with he|he
  · exact le_of_eq (congrArg _ he)
  exact (Angles.tilt_strict he hd).le

theorem Table.On.le_tilt (hz : Z.On P C) (h : d ≤ Z.label P x) :
    Wiring.tilt P d ≤ Z.f x := by
  rw [←hz.tilt]
  rcases h.eq_or_lt with he|he
  · exact le_of_eq (congrArg _ he)
  exact (Angles.tilt_strict he (hz.index x)).le

theorem label_bracket {t : ℕ → ℕ} (hc : Comparable M N A t x)
    (hv : v ≤ x) (hv' : x+v < M)
    (hclose : Close m (t x) d) (hsize : A*N*(m+1) ≤ v) :
    t (x-v) ≤ d ∧ d ≤ t (x+v) := by
  obtain ⟨hl,hr⟩ := hclose
  constructor
  · by_contra! he
    have hb := hc.upper (x-v) x (by omega) le_rfl (by omega)
    have hs := Nat.mul_le_mul_left (A*N) (show t x - t (x-v) + 1 ≤ m+1 by omega)
    omega
  by_contra! he
  have hb := hc.upper x (x+v) le_rfl (by omega) hv'
  have hs := Nat.mul_le_mul_left (A*N) (show t (x+v) - t x + 1 ≤ m+1 by omega)
  omega

theorem label_bracket_back {t : ℕ → ℕ} (hc : Comparable M N A t x)
    (hv : v ≤ x) (hv' : x+v < M)
    (hn : 0 < N) (hsize : A*(v+1) ≤ N*S)
    (hd : t (x-v) ≤ i ∧ i ≤ t (x+v)) : Close S (t x) i := by
  have h₁ := hc.lower (x-v) x (by omega) le_rfl (by omega)
  have h₂ := hc.lower x (x+v) le_rfl (by omega) hv'
  rw [show x-(x-v)=v by omega] at h₁
  rw [Nat.add_sub_cancel_left] at h₂
  have hl := Nat.le_of_mul_le_mul_left (h₁.trans hsize) hn
  have hr := Nat.le_of_mul_le_mul_left (h₂.trans hsize) hn
  exact ⟨by omega,by omega⟩

theorem Table.On.ordinal_inside (hz : Z.On P C)
    (hc : Comparable Z.M Z.N A (Z.label P) x)
    (hspan : CoversRange Z.M Z.f x v Λ)
    (hd : d < (slopeSet P).card) (hclose : Close m (Z.label P x) d)
    (hsize : A*Z.N*(m+1) ≤ v) :
    |Wiring.tilt P d - Z.f x| ≤ 24*v*Λ := by
  obtain ⟨h₁,h₂⟩ := label_bracket hc hspan.left hspan.right hclose hsize
  have hl := hz.tilt_le hd h₁
  have hr := hz.le_tilt h₂
  rw [abs_le]
  constructor <;> linarith only [hl,hr,hspan.whole,
    Z.mono (show x-v ≤ x by omega),Z.mono (show x ≤ x+v by omega)]

theorem Table.On.ordinal_outside (hz : Z.On P C)
    (hc : Comparable Z.M Z.N A (Z.label P) x)
    (hspan : CoversRange Z.M Z.f x v Λ)
    (hi : i < (slopeSet P).card) (hsize : A*(v+1) ≤ Z.N*S)
    (hsmall : 24*|Wiring.tilt P i - Z.f x| < v*Λ) :
    Close S (Z.label P x) i := by
  apply label_bracket_back hc hspan.left hspan.right Z.N_pos hsize
  obtain ⟨hl,hr⟩ := abs_le.mp (le_refl |Wiring.tilt P i - Z.f x|)
  constructor
  · by_contra! he
    linarith only [hz.le_tilt he.le,hsmall,hspan.before,hl]
  by_contra! he
  linarith only [hz.tilt_le hi he.le,hsmall,hspan.after,hr]

end Directions.BandGap.Lift.Polar
