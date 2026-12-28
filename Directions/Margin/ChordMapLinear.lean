module

public import Directions.Margin.JamisonChord
public import Directions.Margin.JamisonTorsionPairs

/-!
# Conformal and anticonformal parts of an affine change of coordinates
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

def hol (F : PlaneMap) := (F.linear 1 - I * F.linear I) / 2
def anti (F : PlaneMap) := (F.linear 1 + I * F.linear I) / 2

theorem map_formula (F : PlaneMap) (z : ℂ) :
    F z = hol F*z + anti F*conj z + F 0 := by
  rw [affine_coords,real_smul,real_smul,hol,anti]
  have hr : z + conj z = 2 * (z.re : ℂ) := by simpa using Complex.add_conj z
  have hi : z - conj z = 2 * (z.im : ℂ) * I := by simpa using Complex.sub_conj z
  have ht : (z - conj z)*I = -(2*(z.im : ℂ)) := by
    rw [hi,mul_assoc,I_mul_I,mul_neg_one]
  linear_combination (F.linear I / 2) * ht - (F.linear 1 / 2) * hr

theorem map_diff (F : PlaneMap) (x y : ℂ) :
    F x - F y = hol F * (x-y) + anti F * (conj x-conj y) := by
  rw [map_formula F x,map_formula F y]
  ring

def round (F : PlaneMap) : Prop := hol F = 0 ∨ anti F = 0

theorem round_scale (hr : round F) :
    ∃ r : ℝ, 0 < r ∧ ∀ x y : ℂ, ‖F x - F y‖ = r * ‖x-y‖ := by
  refine ⟨‖F 1 - F 0‖, norm_pos_iff.mpr (sub_ne_zero.mpr (F.injective.ne one_ne_zero)),?_⟩
  intro x y
  rw [map_diff,map_diff F 1 0]
  rcases hr with ha|ha
  · simp [ha,← map_sub]
  simp [ha]

theorem lengths_map (hr : round F) (P : Finset ℂ) :
    (lengths (P.image F)).card = (lengths P).card := by
  obtain ⟨r,hp,hs⟩ := round_scale hr
  have he : lengths (P.image F) = (lengths P).image (r * ·) := by
    ext t
    constructor
    · intro ht
      obtain ⟨x,hx,y,hy,hxy,rfl⟩ := mem_lengths.mp ht
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
      exact mem_image.mpr ⟨_,mem_lengths.mpr ⟨u,hu,v,hv,fun e => hxy (congrArg F e),rfl⟩,
        (hs u v).symm⟩
    intro ht
    obtain ⟨s,hs',rfl⟩ := mem_image.mp ht
    obtain ⟨x,hx,y,hy,hxy,rfl⟩ := mem_lengths.mp hs'
    exact mem_lengths.mpr ⟨_,mem_image_of_mem F hx,_,mem_image_of_mem F hy,
      F.injective.ne hxy,hs x y⟩
  rw [he,card_image_of_injective _ (mul_right_injective₀ hp.ne')]

end Chord

end Directions
