module

public import Directions.Conic.TypeMotion

/-!
# The unmatched endpoint kills every nonidentity symmetry
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Shapes

open scoped Classical Pointwise
open Wiring Turn Phase
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v d : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}


theorem unpaired_iff (hq : 2≤q) (hg : ‖g‖=1) (hd : Distinct (g^2) (2*q)) :
    x∈twinSet g (-1) (q+1) q ∧ -x∉twinSet g (-1) (q+1) q ↔ x=g^q := by
  rw [paired_iff (by omega) le_rfl,paired_iff (by omega) le_rfl,neg_sq]
  constructor
  · rintro ⟨h,hh⟩
    exact (h.resolve_left (fun e => hh (.inl e))).2
  rintro rfl
  refine ⟨.inr ⟨rfl,rfl⟩,?_⟩
  rintro (h|⟨-,h⟩)
  · obtain ⟨i,hi,he⟩ := mem_arc.mp h
    rw [←pow_mul g q,mul_comm q,pow_mul] at he
    have := hd.inj (pow_ne_zero _ (unit_ne hg)) (by omega) (by omega) he
    omega
  exact hd.sign (unit_ne hg) (i:=q) (j:=q) (by omega) (by omega) (by rw [neg_one_mul,h])

theorem fixed_last (hq : 2≤q) (hg : ‖g‖=1) (hd : Distinct (g^2) (2*q))
    (he : (twinSet g (-1) (q+1) q).image F=twinSet g (-1) (q+1) q)
    (h₀ : F 0=0) : F (g^q)=g^q := by
  obtain ⟨h₁,h₂⟩ := (unpaired_iff hq hg hd).mpr rfl
  apply (unpaired_iff hq hg hd).mp
  refine ⟨he ▸ mem_image_of_mem _ h₁,?_⟩
  rw [←map_sign h₀,←he]
  simpa only [mem_image,F.injective.eq_iff,exists_eq_right] using h₂

theorem odd_motion (hq : 2≤q) (hg : ‖g‖=1) (hd : Distinct (g^2) (2*q)) :
    (twinSet g (-1) (q+1) q).image F=twinSet g (-1) (q+1) q ↔
      F=AffineEquiv.refl _ _ := by
  refine ⟨fun he => ?_,by rintro rfl;exact image_id⟩
  let S := twinSet g (-1) (q+1) q
  have hv : 5≤S.card := by
    have h : Distinct (g^2) (q+1+q-1) := by rwa [show q+1+q-1=2*q by omega]
    rw [show S=twinSet g (-1) (q+1) q from rfl,paired_size hg h (by omega) (by omega)]
    omega
  have h₀ := fixed_centre F hv (paired_unit hg) (fun _ hx => paired_unit hg _ (he ▸ mem_image_of_mem F hx))
  have hu := fixed_last hq hg hd he h₀
  have hh : ‖g^2‖=1 := by rw [norm_pow,hg,one_pow]
  have hd' : Distinct (g^2) (2*(q+1)-2) := by rwa [show 2*(q+1)-2=2*q by omega]
  obtain ⟨hz,⟨h,h₁⟩|⟨h,h₁⟩⟩ := fixes_power (by omega) hd' hh (paired_unit hg) hv
    (square_image (by omega)) he
  · rw [h,Symmetry.rotation_apply hz] at hu
    have ht : F 1=1 := mul_right_cancel₀ (pow_ne_zero _ (unit_ne hg)) (by rw [hu,one_mul])
    rwa [ht,Symmetry.rotation_one] at h
  rw [h,Symmetry.reflection_apply hz] at hu
  have hs : F 1=(g^2)^q := by
    rw [←pow_mul,mul_comm,pow_mul,pow_two]
    calc
      _ = F 1*(conj (g^q)*g^q) := by rw [mul_comm (conj _),unit_conj (by rw [norm_pow,hg,one_pow]),mul_one]
      _ = _ := by rw [←mul_assoc,hu]
  apply (hd q (by omega) (by omega) _).elim
  rw [hs,Nat.add_sub_cancel,pow_two] at h₁
  exact mul_left_cancel₀ (pow_ne_zero q (unit_ne hh)) (by rw [mul_one,h₁])

end Turn.Shapes

end Directions
