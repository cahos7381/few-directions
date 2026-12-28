module

public import Directions.Margin.ChordMapFibres

/-!
# A noncircular ellipse has at most four points at a given radius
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

theorem radial_eq (F : PlaneMap) (hx : ‖x‖ = 1) (he : ‖F x - F 0‖ = r) :
    tilt F * (x^2)^2 + (mean F-↑(r^2))* x^2 + conj (tilt F) = 0 := by
  have ht := radial_factor F hx
  rw [he] at ht
  have h := unit_ne hx
  rw [ht]
  field_simp
  ring

theorem four_radii (hF : ¬ round F) (hu : ∀ x ∈ P, ‖x‖ = 1)
    (he : ∀ x ∈ P, ‖F x - F 0‖ = r) : P.card ≤ 4 := by
  let D := P.image fun x => x^2
  have hd : D.card ≤ 2 := by
    apply quadratic_fibre (B:=mean F - ↑(r^2)) (C:=conj (tilt F)) (tilt_ne hF)
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact radial_eq F (hu x hx) (he x hx)
  refine (card_le_mul_card_image_of_maps_to (f:=fun x => x^2) (t:=D)
    (fun _ hx => mem_image_of_mem _ hx) 2 ?_).trans (Nat.mul_le_mul_left 2 hd)
  exact fun t _ => squared_fibre (a:=t) (fun _ hx => (mem_filter.mp hx).2)

end Chord

end Directions
