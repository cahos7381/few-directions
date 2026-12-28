module

public import Directions.NearMinimum.RootKneser
public import Directions.Occupancy.HullExtract
public import Directions.Occupancy.Interiors

/-!
# An explicit conic rigidity criterion independent of hull size
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Corners

variable {P V A : Finset ℂ} {p : ℂ} {n : ℕ}

theorem conic_rigid (hg : General P) (hs : A ⊆ P) (ha : 5 ≤ A.card) (he : OnConic A)
    (hm : (lines P).card+5 < 2*A.card)
    (hq : 18*(lines P).card < (2*A.card-(lines P).card)^2) :
    EllipseOrCentre P := by
  have hh : OnEllipse A := by
    rcases NormalConic.of_onConic (hg.mono hs) ha he with h|⟨F,h⟩
    · exact h
    have hl := card_le_card (codes_mono (image_mono F hs))
    rw [card_codes_affine F P,←card_lines P] at hl
    have hu : 2*(A.image F).card ≤ (codes (A.image F)).card + 4 := by
      rcases h with h|h
      · apply le_trans _ (Nat.add_le_add_left (by decide : 3 ≤ 4) _)
        exact para_lower (by
          intro x hx
          obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
          exact h y hy)
      exact hyper_lower (by
        intro x hx
        obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
        exact h y hy)
    rw [card_image_of_injective _ F.injective] at hu
    omega
  obtain ⟨F,hF⟩ := hh
  have hu : ∀ x ∈ A.image F, ‖x‖ = 1 := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact hF _ hy
  refine ⟨F,fun x hx => ?_⟩
  by_cases h : F x = 0
  · exact Or.inl h
  right
  by_contra hn
  have ho := Mobius.off_centre_bound (hg.image_affine F) (image_mono F hs) hu
    (mem_image_of_mem F hx) hn h (by
      rwa [card_codes_affine,←card_lines,card_image_of_injective _ F.injective])
  rw [card_codes_affine,←card_lines,card_image_of_injective _ F.injective] at ho
  exact hq.not_ge ho

theorem force (hg : General P) (hs : V ⊆ P) (hv : ∀ x ∈ V, Vertex V x)
    (hc : V.card+1 = n) (hn : 2500 ≤ n) (hm : 2*(lines P).card ≤ 3*n+6) :
    EllipseOrCentre P := by
  obtain ⟨S,F,hS,he,hl,⟨a⟩⟩ := extract hg hs hv (by omega)
  obtain ⟨A,hA,ha,ht⟩ := a.conic hn (by omega) (by omega)
  let B := A.image F.symm
  have hb : B ⊆ P := by
    have := image_mono F.symm (hA.trans hS)
    rwa [image_affine_symm] at this
  have hj : B.card = A.card := card_image_of_injective _ F.symm.injective
  refine conic_rigid hg hb (by omega) (ha.image_affine F.symm) (by omega) ?_
  have hi : 400 ≤ 2*B.card-(lines P).card := by omega
  have hh := Nat.mul_le_mul_right (2*B.card-(lines P).card) hi
  rw [sq]
  omega

theorem centre (hg : General P) (hi : SingleInterior P p) (hn : 2500 ≤ P.card)
    (hm : 2*(lines P).card ≤ 3*P.card+6) : CentredEllipse P p := by
  have he := force hg (erase_subset p P) (by
    intro x hx
    exact (hi.vertex (mem_erase.mp hx).2 (mem_erase.mp hx).1).of_subset (erase_subset ..) hx)
    (by rw [card_erase_of_mem hi.1];omega) hn hm
  exact (he.nonvertex hi.1 hi.not_vertex).1

end Corners

end Directions
