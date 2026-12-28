module

public import Directions.NearMinimum.SpreadSmall

/-!
# Sparse conic bounds in the original plane
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Views

open Corners Grid
open scoped Classical

namespace Spread

variable {I : Finset ℕ} {R : ℕ → Finset Key} {P S O X Y : Finset ℂ}
    {D : Finset ℝ} {i j n r k b q c m N H J K L T W s α β : ℕ}
    {A B : Shape} {z u : Coeff} {p l x y : ℂ} {w μ t : ℝ}
    {E F : Finset (ℕ × ℂ)} {e f : ℕ × ℂ} {Q : ℕ × ℂ → Coeff}

    {U V : ℕ → Finset ℂ} {d : Tri} {G : ℕ × ℂ → Finset ℂ}
    {d₁ : ℕ → Tri} {h : ℕ} {f : Form} {wgt : ℂ → ℕ}
    {g : ℕ}
    {F₀ : PlaneMap} {Z : Finset (Submodule ℝ ℂ)}

theorem Family.sparse (a : Family P I d₁) (hp : General P) (ho : O ⊆ P) (hg : 0<g)
    (hr : I.card ≤ O.card) (hm : O.card ≤ m) (ht : Z.card ≤ m)
    (he : ∀ i ∈ I, V i ⊆ O) (hu : Legal I d₁ V) (hs : Uses I d₁ V Z)
    (hv : I.card*O.card ≤ g*mass I V) (hh : 0<h) (hc : Stabbing I d₁ O h)
    (hq : 1 ≤ q) (hcap : ∀ X ⊆ P, OnConic X → X.card ≤ q+3) :
    O.card^2*I.card^3 ≤ 256*g^4*m^3*h^2*(O.card+I.card*q) := by
  obtain ⟨F,hf⟩ := shear_separates P
  obtain ⟨b,hd⟩ := a.diagram hp F hf
  have ht' : (Z.image (asSlope F)).card ≤ m := card_image_le.trans ht
  have hO := card_image_of_injective O F.injective
  have hah : Stabbing I b.d (O.image F) h := by rw [hd];exact hc.move F
  have hq' : ∀ X ⊆ P.image F, OnConic X → X.card ≤ q+3 := by
    intro X hx he
    have hy := image_mono F.symm hx
    rw [image_affine_symm] at hy
    have hz := hcap _ hy (he.image_affine _)
    rwa [card_image_of_injective _ F.symm.injective] at hz
  have hh' := b.sparse (V:=moved F V) (image_subset_image (f:=F) ho) hg
    (hO.symm ▸ hr) (hO.symm ▸ hm) ht' (fun i hi => image_subset_image (he i hi))
    (Diagram.moved_clean hd ho he hu) (Diagram.moved_uses hd hu hs)
    (by rw [moved_mass,hO];exact hv) hh hah hq hq'
  rwa [hO] at hh'

theorem Family.no_six (a : Family P I d₁) (hp : General P) (hn : 6 ≤ P.card)
    (hr : I.card ≤ P.card) (hb : P.card ≤ b*I.card)
    (hm : P.card ≤ m) (ht : (lines P).card ≤ m)
    (hh : 0<h) (hc : Stabbing I d₁ P h) (hcap : ∀ X ⊆ P, OnConic X → X.card ≤ 5) :
    P.card^4 ≤ 12288*b^3*m^3*h^2 := by
  obtain ⟨he,hu,hv⟩ := a.available hn
  have hz : Uses I d₁ (Spread.available P d₁) (lines P) := by
    intro i hi p h x hx
    exact mem_image.mpr ⟨(x,p),mem_offDiag.mpr ⟨Tri.mem (a.valid _ hi) hx,he _ hi h,
      fun e => hu _ hi _ h (by change x=p at e;exact e ▸ hx)⟩,rfl⟩
  have hl := a.sparse hp (Subset.refl _) (by decide : 0<2) hr hm ht he hu hz hv hh hc
    (by decide : 1≤2) hcap
  apply Nat.le_of_mul_le_mul_left _ (show 0<P.card by omega)
  linarith only [Nat.mul_le_mul_left (P.card^2) (Nat.pow_le_pow_left hb 3),
    Nat.mul_le_mul_left (b^3) hl,Nat.mul_le_mul_left (b^3*m^3*h^2) hr]

end Spread

end Views

end Directions
