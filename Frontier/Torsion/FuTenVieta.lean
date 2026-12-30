/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Torsion.FuTenFour

/-!
# The first two coefficient equations of a weighted diagonal quartic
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

open Polynomial
variable {m : ℕ} {U V : Finset ℂ} {σ : ℂ ≃+* ℂ}
variable {p q r s t x y z w A B : ℂ}

theorem weighted_list (P : ℂ[X]) (hn : P≠0) (hd : P.natDegree≤4)
    (hv : V⊆U) (hu : ∀ i∈U,P.eval i=0)
    (hw : ∀ i∈V,(derivative P).eval i=0) (hc : U.card+V.card=4) :
    ∃ a∈U,∃ b∈U,∃ c∈U,∃ d∈U,∀ z : ℂ,P.eval z=P.coeff 4*((z-a)*(z-b)*(z-c)*(z-d)) := by
  have hi : U.val + V.val ≤ P.roots := by
    rw [Multiset.le_iff_count]
    intro x
    rw [Multiset.count_add,count_roots]
    by_cases hx : x ∈ V
    · rw [Multiset.count_eq_one_of_mem U.nodup (hv hx),
        Multiset.count_eq_one_of_mem V.nodup hx]
      exact (one_lt_rootMultiplicity_iff_isRoot hn).mpr ⟨hu _ (hv hx),hw _ hx⟩
    rw [Multiset.count_eq_zero_of_notMem hx,add_zero]
    by_cases hx' : x ∈ U
    · rw [Multiset.count_eq_one_of_mem U.nodup hx']
      exact rootMultiplicity_pos'.mpr ⟨hn,hu _ hx'⟩
    rw [Multiset.count_eq_zero_of_notMem hx']
    exact Nat.zero_le _
  have hh : (U.val+V.val).card=4 := by rw [Multiset.card_add];exact hc
  have h := (Multiset.card_le_card hi).trans (Polynomial.card_roots' P)
  rw [hh] at h
  have hd' := hd.antisymm h
  have hr := Multiset.eq_of_le_of_card_le hi ((Polynomial.card_roots' P).trans
    (by rw [hh,hd']))
  have hs := splits_iff_card_roots.mpr (show P.roots.card=P.natDegree by rw [←hr,hh,hd'])
  obtain ⟨a,b,c,d,he⟩ := Multiset.card_eq_four.mp hh
  have mem {x : ℂ} (h : x∈({a,b,c,d}:Multiset ℂ)) : x∈U := by
    rw [←he,Multiset.mem_add] at h
    exact h.elim (fun hx => hx) (fun hx => hv hx)
  refine ⟨a,mem (by simp),b,mem (by simp),c,mem (by simp),d,mem (by simp),?_⟩
  intro t
  rw [hs.eval_eq_prod_roots,←hr,he,←hd',coeff_natDegree]
  simp [mul_assoc]

def lead (s q B : ℂ) := B-s*q^2
def traceHalf (s p q B : ℂ) := p*B-s*q
def middleTerm (s p q A B : ℂ) := q^2*A+p^2*B-2*s

/-- The elementary relation between the first power sum and its double.
All expressions are kept homogeneous in the leading coefficient. -/
structure Moment (σ : ℂ ≃+* ℂ) (s p q : ℂ) : Prop where
  nz : lead s q (σ q) ≠ 0
  eq : σ (traceHalf s p q (σ q)) * (lead s q (σ q))^2 =
    s * σ (lead s q (σ q)) *
      (2*(traceHalf s p q (σ q))^2 - middleTerm s p q (σ p) (σ q) * lead s q (σ q))

theorem moment_equation (hs : Sign s)
    (hx : σ x=s*x^2) (hy : σ y=s*y^2) (hz : σ z=s*z^2) (hw : σ w=s*w^2)
    (hn : lead s q (σ q) ≠ 0)
    (he : ∀ a : ℂ,(quartic (ray p q) ((ray (σ p) (σ q)).scale s s)).eval a=
      lead s q (σ q)*((a-x)*(a-y)*(a-z)*(a-w))) :
    Moment σ s p q := by
  let L := lead s q (σ q)
  let T := traceHalf s p q (σ q)
  let M := middleTerm s p q (σ p) (σ q)
  let u := x+y+z+w
  let v := x*y+x*z+x*w+y*z+y*w+z*w
  have h₁ : L*u=2*T := by
    simp only [quartic,ray,Form.scale,eval_sub,eval_mul,eval_add,eval_pow,eval_X,eval_C] at he
    unfold L T u lead traceHalf
    unfold lead at he
    rcases hs with rfl|rfl <;>
      linear_combination (he 2-he (-2)-2*he 1+2*he (-1))/12
  have h₂ : L*v=M := by
    simp only [quartic,ray,Form.scale,eval_sub,eval_mul,eval_add,eval_pow,eval_X,eval_C] at he
    unfold L M v lead middleTerm
    unfold lead at he
    rcases hs with rfl|rfl <;> linear_combination -(he 1+he (-1)-2*he 0)/2
  have h₃ : σ u=s*(u^2-2*v) := by
    unfold u v
    rw [map_add,map_add,map_add,hx,hy,hz,hw]
    ring
  have h₄ := congrArg σ h₁
  rw [map_mul,map_mul,map_ofNat,h₃] at h₄
  refine ⟨hn,?_⟩
  change σ T*L^2=s*σ L*(2*T^2-M*L)
  linear_combination (-L^2*h₄+s*σ L*((L*u+2*T)*h₁-2*L*h₂))/2

end Ten
end Panel
end Fu

end Directions.BandGap.Lift
