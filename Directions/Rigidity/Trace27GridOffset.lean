module

public import Directions.Rigidity.Trace27GridTile

/-!
# Transfer of continuous neighbor growth to a translated grid
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Wolff.Lattice

open Filter MeasureTheory
open scoped Classical Topology
variable {n i j : ℕ} {M C B R a b h t x y : ℝ} {u f g : ℂ → ℝ} {z : ℂ}


def pin (h x y : ℝ) (i j : ℕ) : ℂ := ⟨x+i*h,y+j*h⟩

theorem pin_right (h x y : ℝ) (i j : ℕ) :
    pin h x y i j + h = pin h x y (i+1) j := by
  apply Complex.ext <;> simp [pin]
  ring

theorem pin_up (h x y : ℝ) (i j : ℕ) :
    pin h x y i j + I*h = pin h x y i (j+1) := by
  apply Complex.ext <;> simp [pin]
  ring

theorem pin_left (h x y : ℝ) (hi : 0 < i) (j : ℕ) :
    pin h x y i j - h = pin h x y (i-1) j := by
  rw [sub_eq_iff_eq_add,pin_right,Nat.sub_add_cancel hi]

theorem pin_down (h x y : ℝ) (i : ℕ) (hj : 0 < j) :
    pin h x y i j - I*h = pin h x y i (j-1) := by
  rw [sub_eq_iff_eq_add,pin_up,Nat.sub_add_cancel hj]

theorem sample_pin (u : ℂ → ℝ) (h x y : ℝ) (i j : ℕ) :
    sample u h x y i j = u (pin h x y i j) := rfl

theorem sample_drift (u : ℂ → ℝ) (h x y : ℝ) :
    sample (fun z => localDiff u z h) h x y = drift (sample u h x y) := by
  funext i j
  simp only [sample_pin,localDiff,drift,pin_right,pin_up]

structure Patch (R h x y : ℝ) (n : ℕ) : Prop where
  pos : 0 < h
  small : h ≤ 1
  fit : n*h = 2*R
  first : x ∈ Set.Icc (-R) (-R+h)
  second : y ∈ Set.Icc (-R) (-R+h)

theorem Patch.axis {a : ℝ} (p : Patch R h x y n) (ha : a ∈ Set.Icc (-R) (-R+h))
    (hi : i ≤ n) : |a+i*h| ≤ R+1 := by
  have hi' : (i:ℝ) ≤ n := by exact_mod_cast hi
  have hh : 0 ≤ (i:ℝ)*h := mul_nonneg (by positivity) p.pos.le
  rw [abs_le]
  constructor
  · linarith only [ha.1,hh]
  · linarith only [ha.2,p.fit,p.small,mul_le_mul_of_nonneg_right hi' p.pos.le]

theorem Patch.pin_mem (p : Patch R h x y n) (hi : i ≤ n) (hj : j ≤ n) :
    pin h x y i j ∈ Q (R+1) :=
  ⟨p.axis p.first hi,p.axis p.second hj⟩

theorem Patch.rise (p : Patch R h x y n)
    (hg : ∀ z ∈ Q (R+2), u z < u (z-h) ∨ u z < u (z+h) ∨
      u z < u (z-I*h) ∨ u z < u (z+I*h)) : rising n (sample u h x y) := by
  intro i j hi hi' hj hj'
  have hz := p.pin_mem hi'.le hj'.le
  have hd : R+1 ≤ R+2 := by linarith
  have hh := hg _ (show pin h x y i j ∈ Q (R+2) from ⟨hz.1.trans hd,hz.2.trans hd⟩)
  simpa only [sample_pin,pin_left _ _ _ hi,pin_right,pin_down _ _ _ _ hj,pin_up] using hh

end Wolff.Lattice

end Directions
