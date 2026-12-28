module

public import Directions.Reduction.MiddleUnique

/-!
# A unique balanced center in every direction-critical set
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Median

open scoped Classical
open Wiring Ungar
variable {P Q A B V : Finset ℂ} {x y z p q a b c : ℂ}
  {m n k i j l r s h : ℕ} {f g : ℂ → ℕ} {E : Finset ℕ}

theorem sharp_of_sep (hp : sep P) (hn : ¬Collinear ℝ (P : Set ℂ))
    (hd : (codes P).card + 1 = P.card) : Sharp P (P.card/2) := by
  obtain ⟨x,hx,y,hy,_,_,hxy,_⟩ := Occupancy.heavy_triangle hn (fun _ => 0)
  have h₁ := one_lt_card.mpr ⟨x,hx,y,hy,hxy⟩
  have h₂ := Ungar.direction hn
  have h₃ := slopes_eq hp
  exact ⟨hp,hn,by omega,by omega,by omega⟩

theorem center (hn : ¬Collinear ℝ (P : Set ℂ)) (hd : (codes P).card + 1 = P.card) :
    ∃! o, Balanced P o := by
  obtain ⟨F,hF⟩ := shear_separates P
  have H := sharp_of_sep hF (Ungar.nondegenerate hn F)
    (by rw [card_codes_affine,card_image_of_injective _ F.injective,hd])
  obtain ⟨x,hx,hx'⟩ := (H.proj.board 0).get
    (show (P.image F).card / 2 < (P.image F).card by have := H.pos;omega)
  have h := H.balanced hx hx'
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  have hu := (affine_balance F ha).mp h
  exact ⟨a,hu,fun _ hb => hb.unique hu⟩

theorem opposed (P : Finset ℂ) (hn : ¬Collinear ℝ (P : Set ℂ))
    (hd : (codes P).card + 1 = P.card) :
    ∃ o∈P, ∀ x∈P, x ≠ o → ∃ y∈P, ∃ r : ℝ, r < 0 ∧ y-o = r • (x-o) := by
  obtain ⟨o,ho,_⟩ := center hn hd
  exact ⟨o,ho.1,fun _ hx hne => ho.opp hx hne⟩

end Median

end Directions
