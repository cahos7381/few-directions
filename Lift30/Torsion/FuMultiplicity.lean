/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Torsion.FuBound

/-!
# Tangent multiplicities in the quartic intersection

At a common fixed point, both projective involutions have multiplier
minus one. The elimination polynomial therefore has a double zero.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Directions.BandGap.Lift.Fu

open Complex _root_.Directions.Torsion Chord Polar
open scoped ComplexConjugate
variable {p q a b x y s t : ℂ} {U V : Finset ℂ}

open Polynomial

theorem weighted_product (P : ℂ[X]) (hn : P ≠ 0) (hd : P.natDegree ≤ 4)
    (hv : V ⊆ U) (hu : ∀ i ∈ U, P.eval i = 0)
    (hw : ∀ i ∈ V, (derivative P).eval i = 0) :
    U.card + V.card ≤ 4 ∧ (U.card + V.card = 4 →
      P.coeff 4 ≠ 0 ∧ P.eval 0 = P.coeff 4 * ((∏ i ∈ U, i) * ∏ i ∈ V, i)) := by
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
  have hc := (Multiset.card_le_card hi).trans (Polynomial.card_roots' P)
  rw [Multiset.card_add] at hc
  change U.card + V.card ≤ P.natDegree at hc
  refine ⟨hc.trans hd,?_⟩
  intro he
  have hh : P.natDegree = 4 := by omega
  have hr := Multiset.eq_of_le_of_card_le hi ((Polynomial.card_roots' P).trans
    (by rw [Multiset.card_add,hh];exact he.ge))
  have hs : P.Splits := splits_iff_card_roots.mpr (by
    rw [←hr,Multiset.card_add,hh]
    exact he)
  have he' := hs.coeff_zero_eq_leadingCoeff_mul_prod_roots
  rw [coeff_zero_eq_eval_zero,hh,← hr,Multiset.prod_add,prod_val,prod_val] at he'
  rw [← hh,coeff_natDegree]
  exact ⟨leadingCoeff_ne_zero.mpr hn,by rw [show (-1 : ℂ)^4 = 1 by norm_num,one_mul] at he';exact he'⟩

def quartic (F G : Form) : ℂ[X] :=
  (C F.a * X + C F.b)^2*(C G.c * X^2 + C G.d) -
    (C G.a*X^2+C G.b)*(C F.c*X+C F.d)^2

variable {F G : Form}

theorem quartic_degree (F G : Form) : (quartic F G).natDegree ≤ 4 := by
  unfold quartic
  compute_degree

theorem quartic_head (F G : Form) (s t : ℂ) :
    (quartic F (G.scale s t)).coeff 4 = head F G s t := by
  have hh : (quartic F (G.scale s t)).coeff 4 =
      F.a^2*(G.scale s t).c - (G.scale s t).a*F.c^2 := by unfold quartic;compute_degree!
  rw [hh]
  unfold head Form.scale
  ring

theorem quartic_foot (F G : Form) (s t : ℂ) :
    (quartic F (G.scale s t)).eval 0 = foot F G t := by
  simp [quartic, Form.scale, foot]

theorem quartic_root (hf : F.Holds x y) (hg : G.Holds (x^2) (y^2)) :
    (quartic F G).eval x = 0 := by
  simp only [quartic, eval_sub, eval_mul, eval_X, eval_add, eval_C, eval_pow]
  unfold Form.Holds at hf hg
  linear_combination (G.a*x^2+G.b)*((F.a*x+F.b)*y+(F.c*x+F.d))*hf -
    (F.a*x+F.b)^2*hg

theorem quartic_nonzero (hf : F.Proper) (hm : F.Mixed) (hp : G.Proper) : quartic F G ≠ 0 := by
  intro h
  have hv (t : ℂ) :
      (F.a*t+F.b)^2*(G.c*t^2+G.d)-(G.a*t^2+G.b)*(F.c*t+F.d)^2 = 0 := by
    simpa [quartic] using congrArg (eval t) h
  have h₁ : F.a*F.b*G.c-G.a*F.c*F.d = 0 := by
    linear_combination (hv 2 - hv (-2) - 2*hv 1 + 2*hv (-1))/24
  have h₂ : F.a*F.b*G.d-G.b*F.c*F.d = 0 := by
    linear_combination (hv 1-hv (-1))/4-h₁
  apply Form.not_both hf hm
  · apply (mul_eq_zero.mp _).resolve_left (sub_ne_zero.mpr hp)
    linear_combination G.a*h₂-G.b*h₁
  apply (mul_eq_zero.mp _).resolve_left (sub_ne_zero.mpr hp)
  linear_combination G.c*h₂-G.d*h₁

theorem quartic_fixed (hf : (ray p q).Holds x x)
    (hg : ((ray a b).scale s s).Holds (x^2) (x^2)) :
    (derivative (quartic (ray p q) ((ray a b).scale s s))).eval x = 0 := by
  have hp : p = 2*x-x^2*q := by rw [ray_iff] at hf; linear_combination hf
  have ha : a = 2*s*x^2-s^2*x^4*b := by
    rw [Form.scale_iff,ray_iff] at hg
    linear_combination hg
  simp only [quartic,derivative_sub,derivative_mul,derivative_add,derivative_C,
    derivative_pow,derivative_X,eval_mul,eval_add,eval_sub,eval_pow,eval_C,eval_X,eval_one,
    eval_zero, ray, Form.scale, hp, ha]
  norm_num
  ring

end Directions.BandGap.Lift.Fu
