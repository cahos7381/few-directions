module

public import Lift30.Background.Structure.BorderTypeSquare

/-!
# The endpoint test for a motion between equal squared supports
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


theorem lifts_power (hn : 3≤n) (hd : Distinct g (2*n-2)) (hg : ‖g‖=1)
    (hs : UnitSet S) (hc : 5≤S.card)
    (ha : S.image (·^e)=arc g n) (ht : UnitSet T) (hb : T.image (·^e)=arc g n) (hF : S.image F=T) :
    F 1≠0 ∧ ((F=Symmetry.rotation (F 1) ∧ (F 1)^e=1) ∨
      (F=Symmetry.reflection (F 1) ∧ (F 1)^e=g^(n-1))) := by
  have hu (x : ℂ) (hx : x∈S) : ‖F x‖=1 := ht _ (hF ▸ mem_image_of_mem F hx)
  have h₀ := fixed_centre F hc hs hu
  have hz : F 1≠0 := fun h => one_ne_zero (F.injective (h.trans h₀.symm))
  have hm (i : ℕ) (hi : i<n) : ∃ x : ℂ, x^e=g^i ∧ (F x)^e∈arc g n := by
    have hx : g^i∈S.image (·^e) := by rw [ha];exact mem_arc.mpr ⟨_,hi,rfl⟩
    obtain ⟨x,hx,h⟩ := mem_image.mp hx
    refine ⟨x,h,?_⟩
    rw [←hb]
    exact mem_image_of_mem _ (hF ▸ mem_image_of_mem F hx)
  refine ⟨hz,?_⟩
  rcases Symmetry.orthogonal F h₀ hc hs hu with h|h
  · refine .inl ⟨h,aperiodic hn hd (unit_ne hg) ?_⟩
    intro i hi
    obtain ⟨x,hx,hy⟩ := hm i hi
    rwa [h,Symmetry.rotation_apply hz,mul_pow,hx] at hy
  refine .inr ⟨h,pivot hn hd hg ?_⟩
  intro i hi
  obtain ⟨x,hx,hy⟩ := hm i hi
  rwa [h,Symmetry.reflection_apply hz,mul_pow,←map_pow (starRingEnd ℂ),hx] at hy

theorem staggered_pins (hw : ‖w‖=1) (hg : ‖g‖=1) (hq : 3≤q)
    (hd : Distinct (g^2) (2*q)) (he : w^2=g^2)
    (hF : (staggered w q).image F=staggered g q) :
    w^q=g^q ∧ (F=AffineEquiv.refl _ _ ∨ F=Symmetry.reflection (-(g^q))) := by
  have hv : Distinct (w^2) (2*q) := by rwa [he]
  have hc : 5≤(staggered w q).card := by rw [staggered_count hw hq hv];omega
  have ha : (staggered w q).image (·^2)=arc (g^2) (q+1) := by
    rw [staggered_square (by omega),he]
  have h₁ : F 1∈staggered g q := by
    rw [←hF]
    exact mem_image_of_mem _ ((staggered_mem (by omega)).mpr (.inl rfl))
  have h₂ : F (-(w^q))∈staggered g q := by
    rw [←hF]
    exact mem_image_of_mem _ ((staggered_mem (by omega)).mpr (.inr (.inl rfl)))
  have ht := staggered_tips hg hq hd h₁
  have hr := staggered_tips hg hq hd h₂
  obtain ⟨hz,⟨h,h'⟩|⟨h,h'⟩⟩ := lifts_power (n:=q+1) (by omega)
    (by rw [show 2*(q+1)-2=2*q by omega];exact hd) (by rw [norm_pow,hg,one_pow])
    (staggered_unit hw) hc ha (staggered_unit hg) (staggered_square (by omega)) hF
  · rw [ht.1 h',Symmetry.rotation_one] at h
    subst F
    exact ⟨neg_inj.mp (hr.2 (by simp only [AffineEquiv.refl_apply,neg_sq,swap_square,he])),.inl rfl⟩
  rw [Nat.add_sub_cancel] at h'
  have hz' := ht.2 h'
  rw [hz'] at h
  have h₃ : ‖w^q‖=1 := by rw [norm_pow,hw,one_pow]
  have hl : F (-(w^q))=g^q*conj (w^q) := by
    rw [h,Symmetry.reflection_apply (neg_ne_zero.mpr (pow_ne_zero _ (unit_ne hg))),map_neg,neg_mul_neg]
  have hf := hr.1 (by
    rw [hl,mul_pow,←map_pow (starRingEnd ℂ),show (g^q)^2=(w^q)^2 by rw [swap_square,swap_square,he]]
    exact unit_conj (by rw [norm_pow,h₃,one_pow]))
  rw [hl] at hf
  refine ⟨?_,.inr h⟩
  apply mul_right_cancel₀ (unit_ne (by rw [norm_conj,h₃] : ‖conj (w^q)‖=1))
  rw [hf,unit_conj h₃]

end Turn.Margin

end Directions
