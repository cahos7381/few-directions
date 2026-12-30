/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Torsion.FuTwelveProjective

/-!
# Reading the monic coefficients from the six entries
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

variable {m : ℕ} {U : Finset ℂ} {e f A b c C : ℂ} {F : Form} {σ : ℂ ≃+* ℂ}

namespace Column
variable (d : Column m F U e f)
include d

theorem expansion (hs : Shift m σ) : ∃ A b c C, Expansion F (shade σ F) A b c C (e*f) := by
  let G := shade σ F
  obtain ⟨hl,hp⟩ := full_product (x:=id) Function.injective_id.injOn d.card
    (scale_proper (shade_proper σ d.proper) one_ne_zero one_ne_zero)
    d.proper d.mixed d.holds (d.shifted hs)
  simp only [Form.scale,mul_one,id_eq,d.prod] at hl hp
  have h : normHead F G≠0 := hl
  let L := normHead F G
  refine ⟨-2*(F.a*F.b*G.c-G.a*F.c*F.d)/L,(F.b^2*G.c-G.a*F.d^2)/L,
    (F.a^2*G.d-G.b*F.c^2)/L,-2*(F.a*F.b*G.d-G.b*F.c*F.d)/L,
    h,mul_div_cancel₀ _ h,mul_div_cancel₀ _ h,mul_div_cancel₀ _ h,mul_div_cancel₀ _ h,hp.symm⟩

theorem factored (hs : Shift m σ) (q : Expansion F (shade σ F) A b c C (e*f))
    (z : ℂ) :
    z^4-A*z^3+(b+c)*z^2-C*z+e*f=∏ x∈U,(z-x) := by
  have hz (i) (hi : i∈U) : (quartic F ((shade σ F).scale 1 1)).eval (id i)=0 :=
    quartic_root (d.holds _ hi) (d.shifted hs _ hi)
  have he := fourth_product _ Function.injective_id.injOn d.card (quartic_degree ..) hz z
  rw [q.positive,quartic_head] at he
  apply mul_left_cancel₀ q.lead
  simpa only [id_eq,head,normHead,mul_one,one_mul] using he

theorem first_coeffs (hs : Shift m σ) (q : Expansion F (shade σ F) A b c C (e*f)) :
    A=(∑ x∈U,x) ∧ 2*(b+c)=A^2-σ A ∧ C=e*f*conj A := by
  have he := d.factored hs q
  have hp := d.prod
  obtain ⟨u,v,w,t,h₁,h₂,h₃,h₄,h₅,h₆,rfl⟩ := card_eq_four.mp d.card
  simp only [prod_insert (show u∉({v,w,t}:Finset ℂ) by simp [h₁,h₂,h₃]),
    prod_insert (show v∉({w,t}:Finset ℂ) by simp [h₄,h₅]),
    prod_insert (show w∉({t}:Finset ℂ) by simp [h₆]),prod_singleton] at he hp
  have hu := d.roots u (by simp)
  have hv := d.roots v (by simp)
  have hw := d.roots w (by simp)
  have ht := d.roots t (by simp)
  have ha : A=u+v+w+t := by
    linear_combination (-he 2+he (-2)+2*he 1-2*he (-1))/12
  have hc : C=u*v*w+u*v*t+u*w*t+v*w*t := by linear_combination (he (-1)-he 1)/2-ha
  refine ⟨by simpa [h₁,h₂,h₃,h₄,h₅,h₆,add_assoc] using ha,?_,?_⟩
  · rw [ha,map_add,map_add,map_add,hs _ hu,hs _ hv,hs _ hw,hs _ ht]
    linear_combination he 1+he (-1)+2*hp
  have h := (symmetric_four u v w t (root_unit d.pos hu) (root_unit d.pos hv)
    (root_unit d.pos hw) (root_unit d.pos ht)).1
  rw [ha,←hp,hc]
  linear_combination -h

theorem next_coeffs (hs : Shift m σ) (q : Expansion F (shade σ F) A b c C (e*f)) :
    b-c=e*f-1-(e+f)*(A+e+f) ∧ C= -(e+f)-e*f*(A+e+f) := by
  have h (x) (hx : x=e ∨ x=f) :
      (b-c-(e*f-1-(e+f)*(A+e+f)))*x=C-(-(e+f)-e*f*(A+e+f)) := by
    have ht := d.negative hs hx
    rw [q.negative] at ht
    have hv := (mul_eq_zero.mp ht).resolve_left (neg_ne_zero.mpr q.lead)
    apply mul_left_cancel₀ (unit_ne (root_unit d.pos (d.neg_power hx)))
    rcases hx with rfl|rfl <;> linear_combination hv
  have hu := h e (Or.inl rfl)
  have hv := h f (Or.inr rfl)
  have hw : b-c-(e*f-1-(e+f)*(A+e+f))=0 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr d.distinct)
    linear_combination hu-hv
  exact ⟨sub_eq_zero.mp hw,by rw [hw,zero_mul] at hu;linear_combination -hu⟩

theorem sextet (hs : Shift m σ) (q : Expansion F (shade σ F) A b c C (e*f)) :
    Sextet m U e f := by
  obtain ⟨ha,-,hc⟩ := d.first_coeffs hs q
  have hv := (d.next_coeffs hs q).2
  refine ⟨d.odd,d.card,d.roots,d.left,d.right,d.distinct,d.prod,?_⟩
  have hu := root_unit d.pos d.left
  have hw := root_unit d.pos d.right
  apply mul_left_cancel₀ (mul_ne_zero (unit_ne hu) (unit_ne hw))
  rw [bundle_sum,←ha,map_add,map_add]
  linear_combination hv-hc+f*unit_conj hu+e*unit_conj hw

end Column
end Panel
end Fu

end Directions.BandGap.Lift
