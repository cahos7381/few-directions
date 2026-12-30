/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Pencils.HalfQuintic

/-!
# A labeled five-point projective graph and the normalized equations
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace HalfFan
namespace Residue
open _root_.Directions.Torsion Fu

variable {d : ℕ} {F : Form} {R : ℂ → ℂ → Prop}
    {w a b c x y z l r : ℂ}

structure Diagram (d : ℕ) (F : Form) (R : ℂ → ℂ → Prop) (w a b c x y z l r : ℂ) : Prop where
  primitive : IsPrimitiveRoot w 3
  center : Entry d F R 1 x a
  first : Entry d F R w y b
  second : Entry d F R (w^2) z c
  third : Entry d F R (-w) l c
  fourth : Entry d F R (-(w^2)) r b
  product : a^2=b*c

theorem Five.diagram (h : Five d F R) (hw : IsPrimitiveRoot w 3) :
    ∃ a b c x y z l r, Diagram d F R w a b c x y z l r := by
  have hp : w∈roots 3 := (mem_roots (by decide)).mpr hw.pow_eq_one
  have hq : w^2∈roots 3 := by rw [mem_roots (by decide),←pow_mul,mul_comm,pow_mul,hw.pow_eq_one,one_pow]
  have nonneg {v : ℂ} (hv : v∈roots 3) : v≠ -1 := by
    rintro rfl
    have := (mem_roots (by decide)).mp hv
    norm_num at this
  have neg {v : ℂ} (hv : v∈roots 3) : -v∈roots 6 := by
    rw [mem_roots (by decide),show (-v)^6=v^6 by ring]
    exact (mem_roots (by decide)).mp (sixth_of_third hv)
  obtain ⟨x,a,h₁⟩ := h.sees 1 (one_mem_roots (by decide)) (by norm_num)
  obtain ⟨y,b,h₂⟩ := h.sees w (sixth_of_third hp) (nonneg hp)
  obtain ⟨z,c,h₃⟩ := h.sees (w^2) (sixth_of_third hq) (nonneg hq)
  obtain ⟨l,s,h₄⟩ := h.sees (-w) (neg hp) (neg_injective.ne (hw.ne_one (by decide)))
  have hw' : w^2≠1 := by
    intro he
    exact hw.ne_one (by decide) (by
      have e : w^2*w=1 := hw.pow_eq_one
      rwa [he,one_mul] at e)
  obtain ⟨r,t,h₅⟩ := h.sees (-(w^2)) (neg hq) (neg_injective.ne hw')
  have k : Hooks d F w a b c s t :=
    ⟨hw,h₁.direct,⟨x,h₁.input,by simpa using h₁.holds⟩,
      ⟨hp,h₂.direct,h₄.direct,⟨y,h₂.input,h₂.holds⟩,⟨l,h₄.input,by rw [←neg_mul];exact h₄.holds⟩⟩,
      ⟨hq,h₃.direct,h₅.direct,⟨z,h₃.input,h₃.holds⟩,⟨r,h₅.input,by rw [←neg_mul];exact h₅.holds⟩⟩⟩
  obtain ⟨e,f,g⟩ := h.matched k
  subst t s
  exact ⟨a,b,c,x,y,z,l,r,hw,h₁,h₂,h₃,h₄,h₅,g⟩

namespace Diagram
variable (p : Diagram d F R w a b c x y z l r)
include p

theorem hooks : Hooks d F w a b c c b := by
  have hp : w∈roots 3 := (mem_roots (by decide)).mpr p.primitive.pow_eq_one
  have hq : w^2∈roots 3 := by rw [mem_roots (by decide),←pow_mul,mul_comm,pow_mul,p.primitive.pow_eq_one,one_pow]
  exact ⟨p.primitive,p.center.direct,⟨x,p.center.input,by simpa using p.center.holds⟩,
    ⟨hp,p.first.direct,p.third.direct,⟨y,p.first.input,p.first.holds⟩,
      ⟨l,p.third.input,by rw [←neg_mul];exact p.third.holds⟩⟩,
    ⟨hq,p.second.direct,p.fourth.direct,⟨z,p.second.input,p.second.holds⟩,
      ⟨r,p.fourth.input,by rw [←neg_mul];exact p.fourth.holds⟩⟩⟩

theorem pairs (h : Five d F R) : F.Holds (-x) (-a) ∧ y*z=x^2 ∧ l*r=x^2 := by
  have hx := unit_ne (roots_unit h.pos p.center.input)
  have hb := unit_ne (roots_unit h.pos p.first.direct)
  have hc := unit_ne (roots_unit h.pos p.second.direct)
  have hw := p.primitive.ne_zero (by decide)
  have he := p.primitive.pow_eq_one
  have h₁ : F.Holds x a := by simpa using p.center.holds
  refine ⟨h.opposite p.hooks hx h₁,
    h.pair_product p.hooks hx h₁ p.first.holds (mul_ne_zero hw hb) ?_,
    h.pair_product p.hooks hx h₁ p.third.holds (mul_ne_zero (neg_ne_zero.mpr hw) hc) ?_⟩
  · have ht : a^2/(w*b)=w^2*c := by
      rw [div_eq_iff (mul_ne_zero hw hb)]
      linear_combination p.product - b*c*he
    rw [ht];exact p.second.holds
  have ht : a^2/(-w*c)= -w^2*b := by
    rw [div_eq_iff (mul_ne_zero (neg_ne_zero.mpr hw) hc)]
    linear_combination p.product - b*c*he
  rw [ht];exact p.fourth.holds

theorem determined (h : Five d F R) :
    y/x=((l/x)^3)⁻¹ ∧ (b/a=l/x ∨ b/a=(l/x)⁻¹) := by
  have hm {u v : ℂ} (hu : u∈roots d) (hv : v∈roots d) : u/v∈roots d := by
    rw [mem_roots h.pos,div_pow,(mem_roots h.pos).mp hu,(mem_roots h.pos).mp hv,div_one]
  have hx := unit_ne (roots_unit h.pos p.center.input)
  have ha := unit_ne (roots_unit h.pos p.center.direct)
  have hb := unit_ne (roots_unit h.pos p.first.direct)
  have h₁ : F.Holds x a := by simpa using p.center.holds
  have hw : -w∈roots 6 := by
    rw [mem_roots (by decide),show (-w)^6=w^6 by ring]
    exact (mem_roots (by decide)).mp (sixth_of_third p.hooks.left.cubic)
  have hne : -w≠1 := by
    intro he
    have ht := p.primitive.pow_eq_one
    rw [neg_eq_iff_eq_neg.mp he] at ht
    norm_num at ht
  have hl : l/x≠1 := by
    rw [ne_eq,div_eq_one_iff_eq hx]
    intro h'
    exact distinct_labels h.pos h.coprime hw (one_mem_roots (by decide)) p.third.direct
      p.center.direct hne (h.proper.unique p.third.holds (by rw [h'];exact p.center.holds))
  apply exponents h.pos h.coprime (hm p.third.input p.center.input) (hm p.first.input p.center.input)
    (hm p.first.direct p.center.direct) hl
  apply folded_equation (scale_proper h.proper hx ha) p.primitive (div_ne_zero hb ha)
  · rw [Form.scale_iff,mul_one,mul_one];exact h₁
  · rw [Form.scale_iff,mul_neg_one,mul_neg_one];exact (p.pairs h).1
  · rw [Form.scale_iff,mul_div_cancel₀ _ hx,mul_left_comm,mul_div_cancel₀ _ ha];exact p.first.holds
  have ht : a*(-(w/(b/a)))= -w*c := by
    field_simp [ha,hb]
    linear_combination -w*p.product
  rw [Form.scale_iff,mul_div_cancel₀ _ hx,ht];exact p.third.holds

end Diagram
end Residue
end HalfFan

end Directions.BandGap.Lift

