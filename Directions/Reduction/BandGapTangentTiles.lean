module

public import Directions.Reduction.BandGapTangentCount

/-!
# Square cells recoverable from proximity and two parity bits
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

def tile (r : ℝ) (z : ℂ) : Cell := (⌊z.re/r⌋, ⌊z.im/r⌋)

def modTwo (i : ℤ) : Fin 2 := ⟨(i % 2).toNat, by omega⟩

def phase (r : ℝ) (z : ℂ) : Phase := (modTwo (tile r z).1, modTwo (tile r z).2)

variable {r x y : ℝ} {p z : ℂ}

theorem tile_diameter_aux (hr : 0 < r) (he : ⌊x/r⌋ = ⌊y/r⌋) : |x-y| < r := by
  have h₁ := Int.floor_le (x/r)
  have h₂ := Int.lt_floor_add_one (x/r)
  rw [he] at h₁ h₂
  rw [← div_lt_one hr, ← abs_of_pos hr, ← abs_div, sub_div, abs_lt]
  constructor <;> linarith [Int.floor_le (y/r), Int.lt_floor_add_one (y/r)]

theorem tile_diameter (hr : 0 < r) (he : tile r p = tile r z) : ‖p-z‖ < 2*r := by
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
  refine (norm_le_abs_re_add_abs_im _).trans_lt ?_
  rw [sub_re, sub_im, two_mul]
  exact add_lt_add (tile_diameter_aux hr h₁) (tile_diameter_aux hr h₂)

theorem tile_recover_aux (hr : 0 < r) (h : |x-y| < r)
    (he : modTwo ⌊x/r⌋ = modTwo ⌊y/r⌋) : ⌊x/r⌋ = ⌊y/r⌋ := by
  have hh : |x/r-y/r| < 1 := by
    rw [← sub_div, abs_div, abs_of_pos hr, div_lt_one hr]
    exact h
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hh
  have h₃ : (⌊x/r⌋:ℤ) < ⌊y/r⌋+2 := by
    have : (⌊x/r⌋:ℝ) < (⌊y/r⌋:ℝ)+2 := by linarith [Int.floor_le (x/r), Int.lt_floor_add_one (y/r)]
    exact_mod_cast this
  have h₄ : (⌊y/r⌋:ℤ) < ⌊x/r⌋+2 := by
    have : (⌊y/r⌋:ℝ) < (⌊x/r⌋:ℝ)+2 := by linarith [Int.floor_le (y/r), Int.lt_floor_add_one (x/r)]
    exact_mod_cast this
  have hm := congrArg Fin.val he
  simp only [modTwo] at hm
  omega

theorem tile_recover (hr : 0 < r) (h : ‖p-z‖ < r)
    (he : phase r p = phase r z) : tile r p = tile r z := by
  have hx := (abs_re_le_norm _).trans_lt h
  have hy := (abs_im_le_norm _).trans_lt h
  rw [sub_re] at hx
  rw [sub_im] at hy
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
  exact Prod.ext (tile_recover_aux hr hx h₁) (tile_recover_aux hr hy h₂)

end BandGap

end Directions
