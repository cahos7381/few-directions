module

public import Directions.NearMinimum.WireTail

/-!
# From two thirds on a conic to a subset of an affinely regular polygon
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

variable {α β C T D L : ℕ}

theorem polygon_of_ellipse (hg : General P) (he : EllipseOrCentre P) (hn : 2000≤P.card)
    (hm : 2*(lines P).card+3<3*P.card) :
    ∃ F : PlaneMap, P.image F ⊆ Directions.roots (lines P).card := by
  obtain ⟨F,hF⟩ := he
  have hu (x) (hx : x∈P) : ‖F x‖=1 := by
    rcases hF x hx with h|h
    · have h₀ : CentredEllipse P x := ⟨F,h,fun y hy hne => (hF y hy).resolve_left
        (fun he => hne (F.injective (he.trans h.symm)))⟩
      obtain ⟨m,hc⟩ := centred_classification hg hx h₀ (by unfold productThreshold;omega) (by omega)
      have := hc.size
      have := hc.directions
      omega
    exact h
  have hb : ∀ y∈P.image F, ‖y‖=1 := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact hu x hx
  obtain ⟨G,-,hG,h₁⟩ := normalize_circle hb (card_pos.mp
    (by rw [card_image_of_injective _ F.injective];omega))
  let L := F.trans G
  have hc : ∀ y∈P.image L, ‖y‖=1 := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact (hG _).trans (hu x hx)
  have h₁' : 1∈P.image L := by rw [image_image] at h₁;exact h₁
  have hq : (P.image L).card=P.card := card_image_of_injective _ L.injective
  have hf : (codes (P.image L)).card=(lines P).card := by rw [card_codes_affine,card_lines]
  obtain ⟨m,hp,hs|⟨z,hs⟩⟩ := circle_structure hc h₁' (by unfold productThreshold;omega) (by omega)
  · exact ⟨L,by rw [←hf,hs.card hp];exact hs.sub⟩
  have := hs.size hp (unit_ne (hc _ hs.mem))
  have := hs.card
  omega

theorem polygon_of_major (hg : General P) (hn : 2000≤P.card)
    (hm : 8*(lines P).card≤9*P.card)
    (hs : A⊆P) (he : OnConic A) (ha : 2*P.card≤3*A.card) :
    ∃ F : PlaneMap, P.image F ⊆ Directions.roots (lines P).card := by
  apply polygon_of_ellipse hg _ hn (by omega)
  apply Corners.conic_rigid hg hs (by omega) he (by omega)
  let d := 2*A.card-(lines P).card
  have hd : 5*P.card≤24*d := by unfold d;omega
  have hp : 400≤d := by omega
  change _ < d^2
  nlinarith

end Wiring

end Directions
