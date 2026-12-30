module

public import Lift30.Background.Structure.BorderTypeRotation

/-!
# Affine maps of a sequence punctured at the second term
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Margin

open scoped Classical Pointwise
open Wiring Turn Phase Shapes
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v d : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}
open Real (pi)


theorem punctured_maps (hw : ‖w‖=1) (hg : ‖g‖=1) (hq : 3≤q)
    (hv : Distinct w (4*q+1)) (hd : Distinct g (4*q+1))
    (he : (punctured w q).image F=punctured g q) :
    (w=g ∧ F=AffineEquiv.refl _ _) ∨ (w=g⁻¹ ∧ F=Symmetry.reflection 1) := by
  have hc : 5≤(punctured w q).card := by rw [missing_count hw (by omega) hv];omega
  have hu (x : ℂ) (hx : x∈punctured w q) : ‖F x‖=1 := punctured_unit hg _ (he ▸ mem_image_of_mem F hx)
  have h₀ := fixed_centre F hc (punctured_unit hw) hu
  have hz : F 1≠0 := fun h => one_ne_zero (F.injective (h.trans h₀.symm))
  have hm (i : ℕ) (hi : i≤2*q+1) (hne : i≠1) : F (w^i)∈punctured g q :=
    he ▸ mem_image_of_mem F (punctured_mem.mpr ⟨i,hi,hne,rfl⟩)
  have ht : 2*(2*q+1)-1=4*q+1 := by omega
  rw [←ht] at hd hv
  rcases Symmetry.orthogonal F h₀ hc (punctured_unit hw) hu with h|h
  · have hh := tail_rotation (by omega) hd (unit_ne hg) hv hz (unit_ne hw)
      (fun i hi hn => punctured_mem.mp (by
        have ha := hm i hi hn
        rwa [h,Symmetry.rotation_apply hz] at ha))
    exact .inl ⟨hh.2,by rwa [hh.1,Symmetry.rotation_one] at h⟩
  have hh := tail_rotation (by omega) hd (unit_ne hg) hv.inv hz (inv_ne_zero (unit_ne hw))
    (fun i hi hn => punctured_mem.mp (by
      have ha := hm i hi hn
      rwa [h,Symmetry.reflection_apply hz,map_pow,conj_unit hw] at ha))
  exact .inr ⟨by rw [←hh.2,inv_inv],by rwa [hh.1] at h⟩

theorem punctured_inv (hg : ‖g‖=1) :
    (punctured g q).image (Symmetry.reflection 1)=punctured g⁻¹ q := by
  ext x
  rw [mem_image,punctured_mem]
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨i,hi,hh,rfl⟩ := punctured_mem.mp hy
    exact ⟨i,hi,hh,by rw [Symmetry.reflection_apply one_ne_zero,one_mul,map_pow,conj_unit hg]⟩
  rintro ⟨i,hi,hh,rfl⟩
  exact ⟨_,punctured_mem.mpr ⟨i,hi,hh,rfl⟩,by
    rw [Symmetry.reflection_apply one_ne_zero,one_mul,map_pow,conj_unit hg]⟩

theorem punctured_class (hw : ‖w‖=1) (hg : ‖g‖=1) (hq : 3≤q)
    (hv : Distinct w (4*q+1)) (hd : Distinct g (4*q+1)) :
    affineClass (punctured w q)=affineClass (punctured g q) ↔ w=g ∨ w=g⁻¹ := by
  constructor
  · intro h
    obtain ⟨F,hF⟩ := affineClass_eq_iff.mp h
    exact (punctured_maps hw hg hq hv hd hF).imp And.left And.left
  rintro (rfl|rfl)
  · rfl
  exact (affineClass_eq_iff.mpr ⟨_,punctured_inv hg⟩).symm

theorem punctured_motion (hg : ‖g‖=1) (hq : 3≤q) (hd : Distinct g (4*q+1)) :
    (punctured g q).image F=punctured g q ↔ F=AffineEquiv.refl _ _ := by
  constructor
  · intro he
    rcases punctured_maps hg hg hq hd hd he with ⟨-,h⟩|⟨h,-⟩
    · exact h
    exact (hd 2 (by omega) (by omega) (by
      rw [pow_two]
      exact (congrArg (g*·) h).trans (mul_inv_cancel₀ (unit_ne hg)))).elim
  rintro rfl
  exact image_id

end Turn.Margin

end Directions
