/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Torsion.FuTwelveOrder
public import Frontier.Torsion.FuTwelveExample

/-!
# Reading the exceptional graph in the sixtieth roots
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace Fu
open _root_.Directions.Torsion
open scoped ComplexConjugate
namespace Panel
open Six

open TwelvePanel

variable {m h : ℕ} {U : Finset ℂ} {ω t x e f w : ℂ} {F : Form}

theorem model_relation (s : Shape m ω (x^2)) (hw : IsPrimitiveRoot w 60)
    (hx : w^4=x) (hω : x^5=ω) :
    Nonempty (Relation (2*m) (pole ω (x^2)) (exampleMap w)) := by
  have hu : w^8=x^2 := by rw [←hx,←pow_mul]
  have hv : w^20=ω := by rw [←hω,←hx,←pow_mul]
  have hn : w^10= -ω^2 := by
    rw [←hv,←pow_mul,show (20:ℕ)*2=10+30 by decide,pow_add,phase_half hw,mul_neg_one,neg_neg]
  have ht : w^22= -(x^2)⁻¹ := by
    apply mul_right_cancel₀ s.nt
    rw [neg_mul,inv_mul_cancel₀ s.nt,←hu,←pow_add]
    exact phase_half hw
  refine ⟨1,ω,true,one_pow _,doubled_root s.power,?_⟩
  intro z y _ hy
  rw [pole,s.mirror,ray_iff,flip,ite_eq_left rfl,one_mul]
  simp only [Form.Holds,exampleMap,hu,hv,hn,ht]
  let T := x^2-(x^2)⁻¹
  have hh :
      (ω*z+(x^2+ -(x^2)⁻¹+ -ω^2))*(ω*y⁻¹)=
        (x^2+ -(x^2)⁻¹+ω)*z+ -ω^2 ↔
      (ω*z+T-ω^2)*ω=((T+ω)*z-ω^2)*y := by
    unfold T
    field_simp
    simp only [sub_eq_add_neg,add_assoc]
  rw [hh]
  have h (z y : ℂ) :
      (ω*z+T-ω^2)*ω-((T+ω)*z-ω^2)*y =
        -ω^2*(tip ω (x^2)+z*y*dual ω (x^2)-(z+y)) := by
    unfold T tip dual
    linear_combination (z*y*(x^2-(x^2)⁻¹))*s.third+(z*y-(x^2-(x^2)⁻¹))*s.fourth
  rw [←sub_eq_zero (a:=(ω*z+T-ω^2)*ω),h,mul_eq_zero,or_iff_right
    (neg_ne_zero.mpr (pow_ne_zero _ s.nw)),sub_eq_zero]

theorem Column.canonical (d : Column m F U e f) (hc : 11≤(dom F (2*m)).card) :
    30∣2*m ∧ ∃ w, IsPrimitiveRoot w 60 ∧ Nonempty (Relation (2*m) F (exampleMap w)) := by
  obtain ⟨ω,x,s,hx,⟨r⟩,hp⟩ := d.reduce
  have ha := (r.symm s.twopos).alone s.twopos ((alone_iff d.proper s.twopos).mpr d.alone)
  rw [r.card s.twopos] at hc
  obtain ⟨hω,hu⟩ := primitive_phase s hx ha hc hp
  obtain ⟨w,hw,hv⟩ := lift_phase hu
  obtain ⟨q⟩ := model_relation s hw hv hω
  exact ⟨Nat.mul_dvd_mul_left 2 (hu.dvd_of_pow_eq_one _ hx),w,hw,⟨r.trans q s.twopos⟩⟩

theorem model_anti (hw : IsPrimitiveRoot w 60) (hd : 60∣h) :
    ¬Alone h (exampleMap w) := by
  have hr (k : ℕ) : (w^k)^h=1 := by
    rw [←pow_mul,hw.pow_eq_one_iff_dvd]
    exact dvd_mul_of_dvd_right hd k
  intro ha
  have he : (exampleMap w).Holds (w^23) (w^27) := holds hw (23,27) (by decide)
  have hf : (exampleMap w).Holds (w^53) (w^57) := holds hw (53,57) (by decide)
  rw [show (53:ℕ)=23+30 by decide,show (57:ℕ)=27+30 by decide,pow_add,pow_add,
    phase_half hw,mul_neg_one,mul_neg_one] at hf
  exact ha _ _ (hr 23) (hr 27) he hf

end Panel
end Fu

end Directions.BandGap.Lift
