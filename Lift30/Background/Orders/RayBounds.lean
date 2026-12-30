module

public import Lift30.Background.Orders.RayCost

/-!
# Bounds for all three conductors under an arbitrary real affine change
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Ray

open scoped Classical
open Wiring Corners Jet
variable {P A B U O : Finset ℂ} {a b c d p q x y : ℂ} {F : PlaneMap}
  {h m n v o r s k j L M W : ℕ}

theorem drop_sq (hv : L ≤ v) : v^2 + L^2 = (v-L)^2 + 2*L*v := by
  have h := Nat.sub_add_cancel hv
  generalize v-L = t at *
  rw [←h]
  ring

def Limits (v m h : ℕ) : Prop :=
  v^2+2*v+324 ≤ 54*m ∧ (¬4 ∣ h → v^2+256 ≤ 48*m) ∧
    (Odd h → v^2+16 ≤ 12*m+4*v)

theorem bounds (hg : General P) (hn : 2000 ≤ P.card)
    (hm : 2*(lines P).card + 3 < 3*P.card) (hf : ¬fits P)
    (hs : A ⊆ P) (hh : 0 < h) (ha : A ⊆ roots h) :
    Limits A.card (lines P).card h := by
  by_cases hv : 18 ≤ A.card
  · have hx := inputs hg hn hm hf hs hh ha (by omega : 3 ≤ A.card) (mass hs hh ha)
    have h₁ := drop_sq hv
    have h₂ := drop_sq (by omega : 16 ≤ A.card)
    have h₃ := drop_sq (by omega : 4 ≤ A.card)
    refine ⟨by omega,fun he => ?_,fun ho => ?_⟩
    · have := inputs hg hn hm hf hs hh ha (by omega) (half_mass hg hs hh ha he)
      omega
    have := inputs hg hn hm hf hs hh ha (by omega) (odd_mass hg hs hh ha ho)
    omega
  have hl := Jet.lower hg (by omega)
  have hb := Nat.pow_le_pow_left (by omega : A.card ≤ 18) 2
  exact ⟨by omega,fun _ => by omega,fun _ => by omega⟩

theorem map_fits (F : PlaneMap) (hf : fits (P.image F)) : fits P := by
  obtain ⟨G,hG⟩ := hf
  rw [card_lines_affine] at hG
  refine ⟨F.trans G,?_⟩
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  exact hG (mem_image_of_mem _ (mem_image_of_mem _ hy))

theorem affine_bounds (hg : General P) (hn : 2000 ≤ P.card)
    (hm : 2*(lines P).card + 3 < 3*P.card) (hf : ¬fits P)
    (hs : A ⊆ P) (hh : 0 < h) (ha : A.image F ⊆ roots h) :
    Limits A.card (lines P).card h := by
  have hc := card_image_of_injective P F.injective
  have hd := card_lines_affine F P
  have hb := bounds (hg.image_affine F) (by omega) (by omega)
    (fun he => hf (map_fits F he)) (image_mono F hs) hh ha
  rwa [card_image_of_injective _ F.injective,hd] at hb

end Ray

end Directions
