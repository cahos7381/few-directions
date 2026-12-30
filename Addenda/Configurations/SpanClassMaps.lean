module

public import Addenda.Configurations.SpanClassRigid

/-!
# Every affine equivalence of the interior examples
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Span

open scoped Classical Pointwise
open Wiring Turn Phase Shapes
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v d : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f N H J : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}
open Real (pi)

open Turn.Margin Turn.Rim Turn.Threshold Turn.Petals

open Turn.Rise
open Turn.DoubleArc

theorem Piece.maps (o : Piece w q e N) (u : Piece g q e N)
    (ha : (trim w q e).image F=trim g q e) :
    (w=g ∧ F=AffineEquiv.refl _ _) ∨ (w=g⁻¹ ∧ F=Symmetry.reflection 1) := by
  have hq := o.start
  have hn := o.host
  by_cases he : e=0
  · subst e
    exact punctured_maps o.unit u.unit hq (large_step o.step.1 (by omega))
      (large_step u.step.1 (by omega)) ha
  have hc : 5≤(trim w q e).card := by rw [o.size];omega
  have hu (x : ℂ) (hx : x∈trim w q e) : ‖F x‖=1 :=
    u.circle _ (ha ▸ mem_image_of_mem F hx)
  have h₀ := fixed_centre F hc o.circle hu
  have hz : F 1≠0 := fun h => one_ne_zero (F.injective (h.trans h₀.symm))
  rcases Symmetry.orthogonal F h₀ hc o.circle hu with h|h
  · have hh : (trim w q e).image (F 1*·)=trim g q e := by
      rw [←ha]
      apply image_congr
      intro x _
      exact (congrArg (fun H : PlaneMap => H x) h).trans (Symmetry.rotation_apply hz _) |>.symm
    obtain ⟨hw,hf⟩ := o.rotation u (by omega) hh
    exact .inl ⟨hw,by rwa [hf,Symmetry.rotation_one] at h⟩
  have hh : (trim w⁻¹ q e).image (F 1*·)=trim g q e := by
    rw [←trim_inv o.unit,image_image,←ha]
    apply image_congr
    intro x _
    simp only [Function.comp_apply,Symmetry.reflection_apply one_ne_zero,one_mul]
    exact ((congrArg (fun H : PlaneMap => H x) h).trans (Symmetry.reflection_apply hz _)).symm
  obtain ⟨hw,hf⟩ := o.inv.rotation u (by omega) hh
  exact .inr ⟨by rw [←hw,inv_inv],by rwa [hf] at h⟩

theorem Piece.equiv (o : Piece w q e N) (u : Piece g q e N) :
    affineClass (trim w q e)=affineClass (trim g q e) ↔ w=g ∨ w=g⁻¹ := by
  constructor
  · intro h
    obtain ⟨F,hF⟩ := affineClass_eq_iff.mp h
    exact (o.maps u hF).imp And.left And.left
  rintro (rfl|rfl)
  · rfl
  exact (affineClass_eq_iff.mpr ⟨_,trim_inv u.unit⟩).symm

theorem Piece.motion (o : Piece w q e N) :
    (trim w q e).image F=trim w q e ↔ F=AffineEquiv.refl _ _ := by
  constructor
  · intro he
    rcases o.maps o he with ⟨-,h⟩|⟨h,-⟩
    · exact h
    have := o.start
    have := o.host
    exact (o.long 2 (by omega) (by omega) (by
      rw [pow_two]; exact (congrArg (w*·) h).trans (mul_inv_cancel₀ o.nz))).elim
  rintro rfl
  exact image_id

end Turn.Span

end Directions
