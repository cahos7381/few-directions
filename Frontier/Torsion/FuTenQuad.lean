/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Torsion.FuTenTraces

/-!
# The Klein four group and the involution of a full sign cell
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
namespace Ten

variable {m : ℕ} {F : Form} {a b c d e f g h : ℂ}

theorem Quad.first (x : Quad m a b c d) : a^2=(a*b)*(a*c)*(a*d) := by
  linear_combination -a^2*x.prod

theorem Quad.identify (x : Quad m a b c d) (y : Quad m e f g h) (hm : Odd m)
    (h₁ : e*f=a*b) (h₂ : e*g=a*c) (h₃ : e*h=a*d) : e=a ∧ f=b ∧ g=c ∧ h=d := by
  have he : e^2=a^2 := by rw [y.first,h₁,h₂,h₃,←x.first]
  have he' := (sq_eq_sq_iff_eq_or_eq_neg.mp he).resolve_right (never_neg y.left x.left hm)
  rw [he'] at h₁ h₂ h₃
  have hn := unit_ne (root_unit (positive hm) x.left)
  exact ⟨he',mul_left_cancel₀ hn h₁,mul_left_cancel₀ hn h₂,mul_left_cancel₀ hn h₃⟩

theorem Quad.reciprocal (x : Quad m a b c d) : Quad m a⁻¹ b⁻¹ c⁻¹ d⁻¹ :=
  ⟨by rw [inv_pow,x.left,inv_one],by rw [inv_pow,x.next,inv_one],
   by rw [inv_pow,x.third,inv_one],by rw [inv_pow,x.last,inv_one],
   by rw [←mul_inv,←mul_inv,←mul_inv,x.prod,inv_one]⟩

theorem reciprocal_pair (h : a*b*c*d=1) : a⁻¹*b⁻¹=c*d := by
  rw [←mul_inv]
  exact inv_eq_of_mul_eq_one_right (by linear_combination h)

theorem Quad.back (x : Quad m a b c d) (y : Quad m e f g h) (hm : Odd m)
    (h₁ : e*f=c*d) (h₂ : e*g=b*d) (h₃ : e*h=b*c) :
    e⁻¹=a ∧ f⁻¹=b ∧ g⁻¹=c ∧ h⁻¹=d := by
  apply x.identify y.reciprocal hm
  · rw [←mul_inv,h₁,mul_inv]
    exact reciprocal_pair (by linear_combination x.prod)
  · rw [←mul_inv,h₂,mul_inv]
    exact reciprocal_pair (by linear_combination x.prod)
  rw [←mul_inv,h₃,mul_inv]
  exact reciprocal_pair (by linear_combination x.prod)

def Klein (a b c d e f g h : ℂ) : Prop :=
  (e=a ∧ f=b ∧ g=c ∧ h=d) ∨ (e=b ∧ f=a ∧ g=d ∧ h=c) ∨
  (e=c ∧ f=d ∧ g=a ∧ h=b) ∨ (e=d ∧ f=c ∧ g=b ∧ h=a)

theorem klein_choice (hm : Odd m) (x : Quad m a b c d) (y : Quad m e f g h)
    (h₁ : e*f=a*b ∨ e*f=c*d) (h₂ : e*g=a*c ∨ e*g=b*d) (h₃ : e*h=a*d ∨ e*h=b*c) :
    Klein a b c d e f g h ∨ Klein a b c d e⁻¹ f⁻¹ g⁻¹ h⁻¹ := by
  have xb : Quad m b a d c := ⟨x.next,x.left,x.last,x.third,by linear_combination x.prod⟩
  have xc : Quad m c d a b := ⟨x.third,x.last,x.left,x.next,by linear_combination x.prod⟩
  have xd : Quad m d c b a := ⟨x.last,x.third,x.next,x.left,by linear_combination x.prod⟩
  rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂ <;> rcases h₃ with h₃|h₃
  · exact Or.inl (Or.inl (x.identify y hm h₁ h₂ h₃))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (xd.back y hm (h₁.trans (mul_comm ..)) (h₂.trans (mul_comm ..))
      (h₃.trans (mul_comm ..))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (xc.back y hm h₁ (h₂.trans (mul_comm ..)) (h₃.trans (mul_comm ..))))))
  · exact Or.inl (Or.inr (Or.inl (xb.identify y hm (h₁.trans (mul_comm ..)) h₂ h₃)))
  · exact Or.inr (Or.inr (Or.inl (xb.back y hm (h₁.trans (mul_comm ..)) h₂ h₃)))
  · exact Or.inl (Or.inr (Or.inr (Or.inl (xc.identify y hm h₁ (h₂.trans (mul_comm ..))
      (h₃.trans (mul_comm ..))))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (xd.identify y hm (h₁.trans (mul_comm ..))
      (h₂.trans (mul_comm ..)) (h₃.trans (mul_comm ..))))))
  exact Or.inr (Or.inl (x.back y hm h₁ h₂ h₃))

theorem no_identity (hg : F.Mixed) (hx : Separate a b c d)
    (h₁ : F.Holds a a) (h₂ : F.Holds b b) (h₃ : F.Holds c c) : False := by
  unfold Form.Holds at h₁ h₂ h₃
  have hu : F.a*(a+b)+F.b-F.c=0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hx.ab)
    linear_combination h₁-h₂
  have hv : F.a*(a+c)+F.b-F.c=0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hx.ac)
    linear_combination h₁-h₃
  have ha : F.a=0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hx.bc)
    linear_combination hu-hv
  exact hg.1.elim (fun h => h ha) (fun h => h (by linear_combination a*hu-h₁-a*b*ha))

theorem klein_swap (hg : F.Mixed) (hx : Separate a b c d)
    (ha : F.Holds a e) (hb : F.Holds b f) (hc : F.Holds c g) (hd : F.Holds d h)
    (hk : Klein a b c d e f g h) :
    ∃ x : ℂ, F.Holds a x ∧ F.Holds x a ∧ a≠x := by
  rcases hk with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
  · exact (no_identity hg hx ha hb hc).elim
  · exact ⟨_,ha,hb,hx.ab⟩
  · exact ⟨_,ha,hc,hx.ac⟩
  exact ⟨_,ha,hd,hx.ad⟩

def reciprocal (F : Form) : Form := ⟨F.c,F.d,F.a,F.b⟩

theorem reciprocal_proper (hf : F.Proper) : (reciprocal F).Proper := by
  show F.c*F.b≠F.d*F.a
  rw [mul_comm,mul_comm F.d]
  exact hf.symm

theorem reciprocal_mixed (hg : F.Mixed) : (reciprocal F).Mixed :=
  ⟨hg.2.symm,hg.1.symm⟩

theorem reciprocal_graph (hy : b≠0) : F.Holds a b ↔ (reciprocal F).Holds a b⁻¹ := by
  change (F.a*a+F.b)*b=F.c*a+F.d ↔ (F.c*a+F.d)*b⁻¹=F.a*a+F.b
  rw [←div_eq_mul_inv,div_eq_iff hy,eq_comm]

def reverse (h : ℕ) (F : Form) : Relation h F (reciprocal F) :=
  ⟨1,1,true,one_pow _,one_pow _,fun _ _ _ hy => by rw [one_mul,one_mul];exact reciprocal_graph hy⟩

def identity (h : ℕ) (F : Form) : Relation h F F :=
  ⟨1,1,false,one_pow _,one_pow _,fun _ _ _ _ => by rw [one_mul,one_mul];rfl⟩

end Ten
end Panel
end Fu

end Directions.BandGap.Lift
