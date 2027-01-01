/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Coordinates.TBTorsion

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Toric

open Label Shape
open scoped Pointwise

variable {d n m f : ℕ} {L : Finset ℂ} {g q : Fin d → ℂ}
variable {B : Finset (Grid d)} {x : ℂ}
variable {d' f' : ℕ} {q' : Fin d' → ℂ} {B' : Finset (Grid d')}

/-- The unique change of exponent coordinates. -/
theorem Coordinates.transition (h : Coordinates L q f B) (h' : Coordinates L q' f' B') :
    ∃! E : Grid d ≃ₗ[ℤ] Grid d', ∀ a, (mono q a)^f = (mono q' (E a))^f := by
  obtain rfl := h.order_eq h'
  choose F hF using fun a : Grid d => h'.power (Basis.mono_mem h.free a)
  let U : Grid d →+ Grid d' :=
    { toFun := F
      map_zero' := by
        apply Basis.unique h'.independent h'.pos
        rw [←hF,Basis.mono_zero,Basis.mono_zero]
      map_add' := by
        intro a b
        apply Basis.unique h'.independent h'.pos
        rw [←hF,mono_add h.independent,mono_add h'.independent,mul_pow,mul_pow,hF,hF] }
  have hU : Function.Bijective F := by
    constructor
    · intro a b hab
      apply Basis.unique h.independent h.pos
      rw [hF a,hF b,hab]
    intro b
    obtain ⟨a,ha⟩ := h.power (Basis.mono_mem h'.free b)
    exact ⟨a,Basis.unique h'.independent h'.pos ((hF a).symm.trans ha.symm)⟩
  refine ⟨LinearEquiv.ofBijective U.toIntLinearMap hU,hF,?_⟩
  intro E hE
  ext a i
  exact congrFun (Basis.unique h'.independent h'.pos ((hE a).symm.trans (hF a))) i

theorem Coordinates.isomorphism (h : Coordinates L q f B) (h' : Coordinates L q' f' B') :
    ∃ E : Grid d ≃ₗ[ℤ] Grid d', B.image E = B' ∧ ∀ a, (mono q a)^f = (mono q' (E a))^f := by
  obtain rfl := h.order_eq h'
  obtain ⟨E,hE,_⟩ := h.transition h'
  refine ⟨E,?_,hE⟩
  ext b
  constructor
  · intro hb
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
    obtain ⟨x,hx,t,ht,hxt⟩ := h.realized a ha
    apply h'.power_in hx
    rw [hxt,mul_pow,ht,one_mul,hE]
  intro hb
  obtain ⟨x,hx,t,ht,hxt⟩ := h'.realized b hb
  refine mem_image.mpr ⟨E.symm b,h.power_in hx ?_,E.apply_symm_apply _⟩
  rw [hxt,mul_pow,ht,one_mul,hE,E.apply_symm_apply]

theorem Coordinates.dimension (h : Coordinates L q f B) (h' : Coordinates L q' f' B') :
    d = d' := by
  obtain ⟨E,_⟩ := h.isomorphism h'
  simpa only [Grid,Module.finrank_pi,Fintype.card_fin] using E.finrank_eq

theorem Coordinates.sum_card (h : Coordinates L q f B) (h' : Coordinates L q' f' B')
    (n : ℕ) : (n • B).card = (n • B').card := by
  obtain ⟨E,hE,_⟩ := h.isomorphism h'
  rw [←card_image_of_injective _ E.injective,image_nsmul,hE]

end Toric

end ComplexGap


end Directions.Critical
