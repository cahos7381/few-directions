/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Pencils.HalfAntipode

/-!
# An elementary three-term identity fixes the two free exponents
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace HalfFan
namespace Residue
open _root_.Directions.Torsion Fu

open scoped ComplexConjugate

variable {d : ℕ} {F : Form} {w a b c x y z u v : ℂ}

theorem triple_product (hc : Nat.Coprime 6 d) (hd : 0<d)
    (h₁ : a∈roots d) (h₂ : b∈roots d) (h₃ : c∈roots d)
    (h₄ : x∈roots d) (h₅ : y∈roots d) (h₆ : z∈roots d)
    (hs : a+b+c=x+y+z) : a*b*c=x*y*z := by
  obtain ⟨σ,hσ⟩ := power_galois hd (Nat.Coprime.of_dvd_left (by decide : 2∣6) hc)
  have hv := congrArg σ hs
  simp only [map_add,hσ _ h₁,hσ _ h₂,hσ _ h₃,hσ _ h₄,hσ _ h₅,hσ _ h₆] at hv
  have he : a*b+a*c+b*c=x*y+x*z+y*z := by
    linear_combination (1/2)*(a+b+c+x+y+z)*hs - (1/2)*hv
  have hn : conj (a+b+c)≠0 := by
    rw [map_ne_zero_iff _ (starRingEnd ℂ).injective]
    intro h
    have h' := congrArg σ h
    simp only [map_add,map_zero,hσ _ h₁,hσ _ h₂,hσ _ h₃] at h'
    exact nonvanishing hc hd h₁ h₂ h h'
  have hr {a b c : ℂ} (ha : a∈roots d) (hb : b∈roots d) (hc : c∈roots d) :
      a*b*c*conj (a+b+c)=a*b+a*c+b*c := by
    rw [map_add,map_add]
    linear_combination b*c*unit_conj (roots_unit hd ha) + a*c*unit_conj (roots_unit hd hb) +
      a*b*unit_conj (roots_unit hd hc)
  apply mul_right_cancel₀ hn
  rw [hr h₁ h₂ h₃,hs,hr h₄ h₅ h₆,he]

theorem folded_equation (hf : F.Proper) (hw : IsPrimitiveRoot w 3) (hb : b≠0)
    (h₁ : F.Holds 1 1) (h₂ : F.Holds (-1) (-1)) (h₃ : F.Holds v (w*b))
    (h₄ : F.Holds u (-(w/b))) : v*u*b^2+v*u+b*u=b^2+1+b*v := by
  have hn := hw.ne_zero (by decide)
  have he := Packing.cross hf h₁ h₂ h₃ h₄
  field_simp [hb] at he
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:ℂ)≠0) hn)
  linear_combination 2*b*(u-v)*(primitive_cube hw) - he

theorem exponents (hd : 0<d) (hc : Nat.Coprime 6 d)
    (hu : u∈roots d) (hv : v∈roots d) (hb : b∈roots d) (hne : u≠1)
    (he : v*u*b^2+v*u+b*u=b^2+1+b*v) :
    v=(u^3)⁻¹ ∧ (b=u ∨ b=u⁻¹) := by
  have nb := unit_ne (roots_unit hd hb)
  have nu := unit_ne (roots_unit hd hu)
  have nv := unit_ne (roots_unit hd hv)
  have h₁ : b^2∈roots d := by rw [sq];exact mul_mem_roots hd hb hb
  have h₂ := triple_product hc hd (mul_mem_roots hd (mul_mem_roots hd hv hu) h₁)
    (mul_mem_roots hd hv hu) (mul_mem_roots hd hb hu) h₁ (one_mem_roots hd)
    (mul_mem_roots hd hb hv) he
  have hx : v*u^3=1 := by
    apply mul_left_cancel₀ (mul_ne_zero nv (pow_ne_zero 3 nb))
    linear_combination h₂
  have hg : u^2≠1 := fun h => hne
    (Polar.injective_power hd (Nat.Coprime.of_dvd_left (by decide : 2∣6) hc) hu
      (one_mem_roots hd) (h.trans (one_pow _).symm))
  have hy : (b-u)*(b*u-1)=0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hg)
    linear_combination (u*b^2+u-b)*hx - u^3*he
  rw [mul_eq_zero,sub_eq_zero,sub_eq_zero] at hy
  exact ⟨mul_right_cancel₀ (pow_ne_zero 3 nu) (hx.trans (inv_mul_cancel₀ (pow_ne_zero 3 nu)).symm),
    hy.imp_right fun h => mul_right_cancel₀ nu (h.trans (inv_mul_cancel₀ nu).symm)⟩

end Residue
end HalfFan

end Directions.BandGap.Lift

