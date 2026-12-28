module

public import Directions.Conic.WireLayers

/-!
# A positive fraction of missing directions
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Wiring

open scoped Classical
open Grid Corners Views Views.Spread Observers
variable {P A B V X Y : Finset ℂ} {S : Finset ℝ} {x y z t p q a b c d : ℂ}
    {n m k r i j l u v w g b₀ s e N M K : ℕ}

theorem linear_major (hP : Regular P) (hm : (slopeSet P).card≤P.card+k)
    (hn : 10^25*(k+10)≤P.card) : ∃ X, Full P X ∧ 2*P.card<3*X.card := by
  by_contra! hm'
  have hh := lit_upper hP hm' (by decide : 0<7000000000)
  have hp : 0<P.card := by omega
  have hb := lit_coverage hP hm (by decide : 10^6≤7000002890)
    (by decide : 7000000000+2890≤7000002890) (by omega)
  linarith only [hh,hb,pow_pos hp 2]

theorem linear_range (hg : General P) (hm : (lines P).card≤P.card+k)
    (hn : 10^25*(k+10)≤P.card) :
    ∃ F : PlaneMap, P.image F ⊆ Directions.roots (lines P).card := by
  obtain ⟨F,hF⟩ := shear_separates P
  have hp := card_image_of_injective P F.injective
  have hq := card_lines_affine F P
  have he : (slopeSet (P.image F)).card≤(P.image F).card+k :=
    le_trans card_image_le (by rwa [←card_lines,hq,hp])
  have hu : Regular (P.image F) := ⟨hg.image_affine F,hF⟩
  obtain ⟨X,hx,ha⟩ := linear_major hu he (by rwa [hp])
  obtain ⟨G,hi⟩ := polygon_of_major hu.gen (by omega) (by omega) hx.sub hx.conic ha.le
  rw [hq,image_image] at hi
  exact ⟨F.trans G,hi⟩

end Wiring

end Directions
