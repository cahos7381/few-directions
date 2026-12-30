/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Windows.AngleLengths

/-!
# An explicit condition on the angular gaps seen at other observers
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Angles

open Wiring Rank.Projection
variable {P A X U Y : Finset ℂ} {K n M C B D H L R S T q k m t i j a b : ℕ}
  {x y z u p w : ℂ} {e : ℂ × ℂ}

variable {g : Test} {Z : Finset ℂ} {ρ : ℝ}

/-- Every actual slope within the indicated real radius belongs to the
specified interval of physical indices. -/
def Lens (P : Finset ℂ) (S T t d : ℕ) (ρ : ℝ) :=
  ∀ j < (slopeSet P).card, Close T t j →
    ∀ i < (slopeSet P).card, |tilt P i-tilt P j| ≤ 64*ρ*|tilt P d-tilt P j| → Close S j i

def Scene (g : Test) (P : Finset ℂ) (S T : ℕ) (x y : ℂ) :=
  ∃ u ∈ P, x ≠ u ∧ length P (x,u) y*T ≤ (lines P).card ∧
    ∃ (ρ : ℝ) (Z : Finset ℂ), 64*ρ ≤ 1 ∧ Z ⊆ P ∧
      (∀ z ∈ Z, x ≠ z → tick P x z = tick P x u ∧ |(z-x).re| ≤ ρ*|(y-x).re|) ∧
      Lens P S (length P (x,u) y*T) (tick P x y) (tick P x u) ρ ∧
      (∀ Q : Finset ℂ, Z ⊆ Q → Q ⊆ P → (x,u) ∈ g Q)

theorem extent (hp : |(y-x).re| ≤ 32*|(p-x).re|) (hy : x.re ≠ y.re)
    (hz : |(z-x).re| ≤ ρ*|(y-x).re|) (hr : 64*ρ ≤ 1) :
    0 < |(z-p).re| ∧ |(y-x).re| ≤ 64*|(z-p).re| := by
  have h : |(p-x).re| ≤ |(z-p).re| + |(z-x).re| := by
    rw [show (p-x).re = (z-x).re-(z-p).re by simp]
    exact (abs_sub ..).trans_eq (add_comm ..)
  have hh : 0 < |(y-x).re| := abs_pos.mpr (sub_ne_zero.mpr hy.symm)
  have hh' := mul_le_mul_of_nonneg_right hr hh.le
  constructor <;> linarith

theorem projected (hc : Rank.Projection.Clean P)
    (hx : x ∈ P) (hp : p ∈ P) (hz : z ∈ P)
    (hxp : x ≠ p) (hxz : x ≠ z) (hy : x.re ≠ y.re)
    (hn : |(y-x).re| ≤ 32*|(p-x).re|) (hs : |(z-x).re| ≤ ρ*|(y-x).re|)
    (hr : 64*ρ ≤ 1) :
    p ≠ z ∧ |slope p z-slope x p| ≤ 64*ρ*|slope x z-slope x p| := by
  obtain ⟨h₁,h₂⟩ := extent hn hy hs hr
  have hpz : p ≠ z := by rintro rfl;simp at h₁
  have h₃ : 0 ≤ ρ := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hs)
    (abs_pos.mpr (sub_ne_zero.mpr hy.symm))
  have h : level (slope x p) (p-x) = 0 := by
    apply abs_eq_zero.mp
    rw [abs_level_eq (hc.re_ne hx hp hxp),sub_self,abs_zero,zero_mul]
  have he : level (slope x p) (z-p) = level (slope x p) (z-x) := by
    simp only [level,Complex.sub_im,Complex.sub_re] at h ⊢
    linear_combination -h
  refine ⟨hpz,?_⟩
  apply le_of_mul_le_mul_right _ h₁
  rw [←abs_level_eq (hc.re_ne hp hz hpz),he,abs_level_eq (hc.re_ne hx hz hxz)]
  calc
    _ ≤ |slope x z-slope x p| * (ρ*(64*|(z-p).re|)) :=
      mul_le_mul_of_nonneg_left (hs.trans (mul_le_mul_of_nonneg_left h₂ h₃)) (abs_nonneg _)
    _ = _ := by ring

theorem Lens.sector (hl : Lens P S T t (tick P x z) ρ)
    (hc : Rank.Projection.Clean P) (hS : 0 < S)
    (hx : x ∈ P) (hp : p ∈ P) (hz : z ∈ P)
    (hxp : x ≠ p) (hxz : x ≠ z) (hy : x.re ≠ y.re)
    (hn : |(y-x).re| ≤ 32*|(p-x).re|) (hs : |(z-x).re| ≤ ρ*|(y-x).re|)
    (hr : 64*ρ ≤ 1) (ht : Close T t (tick P x p)) :
    z ∈ Angles.sector P S p (tick P p x/S) := by
  obtain ⟨hpz,h⟩ := projected hc hx hp hz hxp hxz hy hn hs hr
  have h₁ : Wiring.Edge P (tick P x p) x p := ⟨hx,hp,hxp,rfl⟩
  have h₂ : Wiring.Edge P (tick P p z) p z := ⟨hp,hz,hpz,rfl⟩
  have h₃ : Wiring.Edge P (tick P x z) x z := ⟨hx,hz,hxz,rfl⟩
  rw [tick_symm P p x]
  apply sector_mem hz hS
  apply hl _ h₁.bound ht _ h₂.bound
  rwa [h₁.tilt_eq,h₂.tilt_eq,h₃.tilt_eq]

end Directions.BandGap.Lift.Angles
