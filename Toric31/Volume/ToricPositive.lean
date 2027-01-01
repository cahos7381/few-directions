/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.ToricBase

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Toric.Volume

open Label
open scoped Pointwise Topology

variable {d n m f N : ℕ} {B : Finset (Grid d)} {i : Fin d}
variable {q p : Fin d → ℂ} {x y τ : ℂ} {L U : Finset ℂ}

theorem mono_real (hr : ∀ i,(q i).im = 0) (a : Grid d) :
    mono q a = ((∏ i, (q i).re ^ a i : ℝ) : ℂ) := by
  have he (i : Fin d) : ((q i).re:ℂ) = q i := Complex.ext rfl (hr i).symm
  simp only [mono,Complex.ofReal_prod,Complex.ofReal_zpow,he]

theorem mono_positive (hr : ∀ i,(q i).im = 0) (hp : ∀ i, 0 < (q i).re) (a : Grid d) :
    (mono q a).im = 0 ∧ 0 < (mono q a).re := by
  rw [mono_real hr,Complex.ofReal_im,Complex.ofReal_re]
  exact ⟨rfl,prod_pos fun i _ => zpow_pos (hp i) _⟩

/-- Every exponent set gives a set of distinct positive real multipliers. -/
theorem positive_image (hi : AlgebraicIndependent ℚ q) (hr : ∀ i,(q i).im = 0)
    (hp : ∀ i,0 < (q i).re) (B : Finset (Grid d)) :
    (∀ u∈B.image (mono q), u.im=0) ∧ (∀ u∈B.image (mono q), 0<u.re) ∧
      (B.image (mono q)).card = B.card := by
  have h (u : ℂ) (hu : u∈B.image (mono q)) : u.im=0 ∧ 0<u.re := by
    obtain ⟨a,_,rfl⟩ := mem_image.mp hu
    exact mono_positive hr hp a
  exact ⟨fun u hu => (h u hu).1,fun u hu => (h u hu).2,
    card_image_of_injective _ (Basis.inj hi)⟩

end Toric.Volume

end ComplexGap


end Directions.Critical
