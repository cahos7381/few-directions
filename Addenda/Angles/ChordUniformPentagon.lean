module

public import Directions.Margin.JamisonOddDistance
public import Directions.Occupancy.Coordinates
public import Directions.Occupancy.Fresh

/-!
# Four equidistant neighbours in an affinely regular pentagon
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Chord

open scoped Classical Pointwise
variable {P S : Finset ℂ} {s : Finset (ℂ × ℂ)} {h m : ℕ}
variable {x y z w a b g u v : ℂ} {r ρ : ℝ} {F : PlaneMap}


def stretch : PlaneMap := changeAxes 1 0 0 (Real.sqrt 5) 0 0 (by simp)

theorem stretch_norm (z : ℂ) :
    ‖stretch z‖^2 = z.re^2 + 5*z.im^2 := by
  rw [← normSq_eq_norm_sq, normSq_apply]
  simp [stretch]
  nlinarith [congrArg (· * z.im^2) (Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num))]

theorem stretch_zero : stretch 0 = 0 := by
  apply Complex.ext <;> simp [stretch]

theorem stretch_odd : stretch (-x) = -stretch x := by
  apply Complex.ext <;> simp [stretch]

theorem stretch_anisotropic : ¬round stretch := by
  intro h
  obtain ⟨r,_,he⟩ := round_scale h
  have h₁ := stretch_norm 1
  have h₂ := stretch_norm I
  have he₁ := he 1 0
  have he₂ := he I 0
  simp [stretch_zero] at he₁ he₂
  rw [he₁] at h₁
  rw [he₂] at h₂
  norm_num at h₁ h₂
  rcases h₁ with rfl | rfl <;> norm_num at h₂

theorem fifth_real (hx : x ∈ roots 5) (hn : x ≠ 1) :
    4*x.re^2 + 2*x.re - 1 = 0 := by
  have h₁ : x^5 = 1 := (mem_roots (by decide : 0 < 5)).mp hx
  have h₂ : x^4+x^3+x^2+x+1 = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hn)
    linear_combination h₁
  have hh : x * conj x = 1 := by
    rw [mul_conj,normSq_eq_norm_sq,roots_unit (by decide : 0 < 5) hx]
    simp
  have hs : x+conj x = 2 * (x.re : ℂ) := by simpa using Complex.add_conj x
  have hm : (x+conj x)^2 + (x+conj x) - 1 = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 (unit_ne (roots_unit (by decide : 0 < 5) hx)))
    linear_combination h₂ + (2*x^2+x*conj x+x+1) * hh
  rw [hs] at hm
  have he : 4 * (x.re : ℂ)^2 + 2 * (x.re : ℂ) - 1 = 0 := by linear_combination hm
  exact_mod_cast he

theorem fifth_distance (hx : x ∈ roots 5) (hn : x ≠ 1) :
    ‖stretch x-stretch 1‖ = Real.sqrt 5 := by
  have hu : x.re*x.re+x.im*x.im = 1 := by
    rw [← normSq_apply,normSq_eq_norm_sq,roots_unit (by decide : 0 < 5) hx,one_pow]
  have he : stretch x-stretch 1 = stretch (x-1) := by
    apply Complex.ext <;> simp [stretch]
  rw [he]
  refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
  rw [stretch_norm,Real.sq_sqrt (by norm_num)]
  simp only [sub_re,sub_im,one_re,one_im,sub_zero]
  nlinarith [fifth_real hx hn]

end Chord

end Directions
