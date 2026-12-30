/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Pencils.HalfSeed

/-!
# Valuations of a pentagon map and all its denominators
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace HalfFan
namespace Residue
open _root_.Directions.Torsion Fu

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {v : Valuation ℂ Γ}
    {d : ℕ} {w u b : ℂ} {t : ℂ × ℂ}

private theorem unit_diff {x y : ℂ} (hx : v x=1) (hy : v y=1)
    (he : red v x≠red v y) : v (x-y)=1 :=
  (v.map_sub_le hx.le hy.le).eq_or_lt.resolve_right (fun h => he ((red_eq hx.le hy.le).mpr h))

namespace Seed
variable (s : Seed v w u b d)
include s

theorem vu : v u=1 := valroot v s.pos s.root
theorem vb : v b=1 := valroot v s.pos s.other
theorem vw : v w=1 := valroot v (by decide : 0<3) ((mem_roots (by decide)).mpr s.primitive.pow_eq_one)

theorem ru : red v u=1 := ((red_eq s.vu.le (map_one v).le).mpr s.close).trans (red_one v)

theorem rb : red v b=1 := by
  rcases s.orientation with h|h
  · rw [h,s.ru]
  rw [h,←one_div,red_div (map_one v) s.vu,s.ru,red_one,div_one]

theorem rw_ne : red v w≠1 := by
  rw [←red_one v,ne_eq,red_eq s.vw.le (map_one v).le,cube_separated s.small_char.2 s.primitive]
  exact lt_irrefl _

theorem no_negative (ht : t∈pentagon w u b) : v (1+t.1)=1 ∧ v (1+t.2)=1 := by
  have hw : red v w^3=1 := by rw [←red_pow s.vw,s.primitive.pow_eq_one,red_one]
  have h₁ : (1:κ v)≠ -1 := by
    intro h
    exact odd_char s.small_char.1 (by linear_combination h)
  have h₂ : red v w≠ -1 := by intro h;rw [h,show (-1:κ v)^3= -1 by ring] at hw;exact h₁ hw.symm
  have h₃ : red v w^2≠ -1 := by
    intro h
    have he : (red v w^2)^3=1 := by rw [←pow_mul,mul_comm,pow_mul,hw,one_pow]
    rw [h,show (-1:κ v)^3= -1 by ring] at he
    exact h₁ he.symm
  have h₄ : red v w^2≠1 := by
    intro h
    rw [pow_succ,h,one_mul] at hw
    exact s.rw_ne hw
  have hs : v (u^3)=1 := by rw [map_pow,s.vu,one_pow]
  have hq : v (w^2)=1 := by rw [map_pow,s.vw,one_pow]
  have hn : v (w/b)=1 := by rw [map_div₀,s.vw,s.vb,div_one]
  have hm : v (w^2*b)=1 := by rw [map_mul,hq,s.vb,one_mul]
  have ha : red v t.1=1 ∧ red v t.2≠ -1 := by
    simp only [pentagon,mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl
    · exact ⟨red_one v,by rw [red_one];exact h₁⟩
    · constructor
      · dsimp;rw [←one_div,red_div (map_one v) hs,red_pow s.vu,s.ru,red_one,one_pow,div_one]
      dsimp;rw [red_mul s.vw.le s.vb.le,s.rb,mul_one];exact h₂
    · constructor
      · dsimp;rw [red_pow s.vu,s.ru,one_pow]
      dsimp;rw [red_div hq s.vb,s.rb,div_one,red_pow s.vw];exact h₃
    · refine ⟨s.ru,?_⟩
      dsimp;rw [red_neg hn.le,red_div s.vw s.vb,s.rb,div_one]
      exact neg_injective.ne s.rw_ne
    constructor
    · dsimp;rw [←one_div,red_div (map_one v) s.vu,s.ru,red_one,div_one]
    dsimp;rw [red_neg hm.le,red_mul hq.le s.vb.le,s.rb,mul_one,red_pow s.vw]
    exact neg_injective.ne h₄
  have hu {x : ℂ} (hx : v x=1) (h : red v x≠ -1) : v (1+x)=1 := by
    rw [add_comm,←sub_neg_eq_add]
    exact unit_diff hx (by rw [v.map_neg,map_one]) (by rw [red_neg (map_one v).le,red_one];exact h)
  exact ⟨hu (valroot v s.pos6 (s.rooted ht).1) (ha.1.symm ▸ h₁),
    hu (valroot v s.pos6 (s.rooted ht).2) ha.2⟩

theorem levels : v (w+b*u)=1 ∧ v (w*u+b)=1 ∧
    v ((w*u+b)-(w+b*u))=v (u-1) ∧ v ((w*u+b)+(w+b*u))=1 := by
  have ha : v (w+1)=1 := by
    rw [show w+1= -(w^2) by linear_combination primitive_cube s.primitive]
    rw [v.map_neg,map_pow,s.vw,one_pow]
  have hb : v (b*u-1)<1 := by
    rw [←red_eq (by rw [map_mul,s.vb,s.vu,one_mul]) (map_one v).le,
      red_mul s.vb.le s.vu.le,s.rb,s.ru,red_one,one_mul]
  have hx : v (w+b*u)=1 := by
    have hs : v ((w+b*u)-(w+1))<v (w+1) := by rw [add_sub_add_left_eq_sub,ha];exact hb
    exact (v.map_eq_of_sub_lt hs).trans ha
  have ht : v ((w*u+b)-(w+b*u))=v (u-1) := by
    rw [show (w*u+b)-(w+b*u)=(u-1)*(w-b) by ring,map_mul,
      unit_diff s.vw s.vb (by rw [s.rb];exact s.rw_ne),mul_one]
  have hy := ht.trans_lt s.close
  have hz := (v.map_eq_of_sub_lt (hy.trans_eq hx.symm)).trans hx
  exact ⟨hx,hz,ht,unit_sum s.small_char.1 hz hy⟩

theorem den (ht : t∈pentagon w u b) : v (-(w+b*u)*t.1+(w*u+b))=v (u-1) := by
  have he := s.holds ht
  simp only [rotor,Form.Holds] at he
  have h : (-(w+b*u)*t.1+(w*u+b))*(1+t.2)=((w*u+b)-(w+b*u))*(1+t.1) := by
    linear_combination he
  have hv := congrArg v h
  rw [map_mul,map_mul,(s.no_negative ht).1,(s.no_negative ht).2,mul_one,mul_one,
    s.levels.2.2.1] at hv
  exact hv

end Seed
end Residue
end HalfFan

end Directions.BandGap.Lift

