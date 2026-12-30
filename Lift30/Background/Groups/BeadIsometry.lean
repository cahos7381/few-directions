module

public import Lift30.Background.Results.JamisonClosing

/-!
# Conjugation and affine equivalence of two sets of roots
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Neck

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical Turn.Run Turn.Rim
variable {P Q S V R A B C U W T : Finset ℂ} {F L : PlaneMap}
  {x y z v w u a b c g p q α β δ : ℂ} {i j k l h n m N r t d : ℕ}
theorem turned (S : Finset ℂ) : shift (-1) S=-S := by
  simp [shift,neg_def]

theorem shift_neg (x : ℂ) (S : Finset ℂ) : shift (-x) S= -(shift x S) := by
  rw [←turned,shift_comp,neg_one_mul]

theorem shift_back (hx : x≠0) (S) : shift x⁻¹ (shift x S)=S := by
  rw [shift_comp,inv_mul_cancel₀ hx,shift_one]

theorem shift_reflect (hs : UnitSet S) (hx : x≠0) :
    shift x S⁻¹=S.image (Symmetry.reflection x) := by
  rw [shift,Finset.inv_def,image_image]
  refine image_congr fun z hz => ?_
  rw [Function.comp_apply,Symmetry.reflection_apply hx,inv_eq_of_mul_eq_one_right
    (unit_conj (hs _ hz))]

theorem affine_iff (hs : UnitSet S) (ht : UnitSet T) (hc : 5≤S.card) :
    affineClass S=affineClass T ↔
      ∃ x : ℂ, x≠0 ∧ (shift x S=T ∨ shift x S⁻¹=T) := by
  rw [affineClass_eq_iff]
  constructor
  · rintro ⟨F,rfl⟩
    have hv : ∀ z∈S, ‖F z‖=1 := fun _ hz => ht _ (mem_image_of_mem _ hz)
    have hf := fixed_centre F hc hs hv
    have hn : F 1≠0 := hf ▸ F.injective.ne one_ne_zero
    refine ⟨F 1,hn,?_⟩
    rw [shift_rotate hn,shift_reflect hs hn]
    exact (Symmetry.orthogonal F hf hc hs hv).imp
      (fun h => congrArg (fun L : PlaneMap => S.image L) h.symm)
      (fun h => congrArg (fun L : PlaneMap => S.image L) h.symm)
  rintro ⟨x,hx,he⟩
  rw [shift_rotate hx,shift_reflect hs hx] at he
  exact he.elim (fun h => ⟨_,h⟩) (fun h => ⟨_,h⟩)

theorem inverse_sub (hp : 0<N) (hs : S⊆roots N) : S⁻¹⊆roots N := by
  intro x hx
  obtain ⟨z,hz,rfl⟩ := mem_inv.mp hx
  exact inv_mem_roots hp (hs hz)

theorem shift_param (hp : 0<N) (hs : S⊆roots N) (ht : shift x S⊆roots N)
    (hh : S.Nonempty) : x∈roots N := by
  obtain ⟨z,hz⟩ := hh
  have he := div_root hp (ht (mem_shift.mpr ⟨z,hz,rfl⟩)) (hs hz)
  rwa [mul_div_cancel_right₀ _ (unit_ne (roots_unit hp (hs hz)))] at he

end Turn.Neck

end Directions
