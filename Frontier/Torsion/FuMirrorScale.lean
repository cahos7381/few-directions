/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Torsion.FuMaxGraph

/-!
# Self-inversive coordinates for a projectivity carrying a circle to a circle
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace Fu
open _root_.Directions.Torsion
open scoped ComplexConjugate

variable {ι : Type*} {T : Finset ι} {x y : ι → ℂ} {F G : Form} {m : ℕ} {s t : ℂ}

open Polynomial in
theorem common_multiple (hi : Set.InjOn x ↑T) (hc : 2<T.card) (hp : F.Proper)
    (hf : ∀ i∈T,F.Holds (x i) (y i)) (hg : ∀ i∈T,G.Holds (x i) (y i)) :
    ∃ z : ℂ, G.a=z*F.a ∧ G.b=z*F.b ∧ G.c=z*F.c ∧ G.d=z*F.d := by
  let P := (C G.a * X + C G.b)*(C F.c * X + C F.d) -
    (C F.a*X+C F.b)*(C G.c*X+C G.d)
  have hd : P.natDegree ≤ 2 := by unfold P;compute_degree
  have hz : P = 0 := by
    apply vanish P hi (hd.trans_lt hc)
    intro i h
    simp only [P,eval_sub,eval_mul,eval_X,eval_add,eval_C]
    have h₁ := hf i h
    have h₂ := hg i h
    unfold Form.Holds at h₁ h₂
    linear_combination (F.a*x i+F.b)*h₂ - (G.a*x i+G.b)*h₁
  have he (a : ℂ) : (G.a*a+G.b)*(F.c*a+F.d)-(F.a*a+F.b)*(G.c*a+G.d)=0 := by
    simpa only [P,eval_sub,eval_mul,eval_X,eval_add,eval_C] using
      (show eval a P=0 by rw [hz,eval_zero])
  have h₀ : G.b*F.d=F.b*G.d := by linear_combination he 0
  have h₁ : G.a*F.c=F.a*G.c := by linear_combination (he 1+he (-1))/2-h₀
  have h₂ : G.a*F.d-F.b*G.c=F.a*G.d-G.b*F.c := by linear_combination (he 1-he (-1))/2
  refine ⟨(G.a*F.d-F.b*G.c)/(F.a*F.d-F.b*F.c),?_,?_,?_,?_⟩
  · rw [div_mul_eq_mul_div,eq_div_iff (sub_ne_zero.mpr hp)]
    linear_combination -F.b*h₁
  · rw [h₂,div_mul_eq_mul_div,eq_div_iff (sub_ne_zero.mpr hp)]
    linear_combination F.a*h₀
  · rw [div_mul_eq_mul_div,eq_div_iff (sub_ne_zero.mpr hp)]
    linear_combination -F.d*h₁
  rw [h₂,div_mul_eq_mul_div,eq_div_iff (sub_ne_zero.mpr hp)]
  linear_combination F.c*h₀

def Mirror (F : Form) : Prop :=
  ∃ z : ℂ, ‖z‖=1 ∧ conj F.d=z*F.a ∧ conj F.c=z*F.b ∧ conj F.b=z*F.c ∧ conj F.a=z*F.d

theorem mirror_of_three (hi : Set.InjOn x ↑T) (hc : 2<T.card) (hp : F.Proper)
    (hf : ∀ i∈T,F.Holds (x i) (y i)) (hx : ∀ i∈T,‖x i‖=1) (hy : ∀ i∈T,‖y i‖=1) :
    Mirror F := by
  obtain ⟨z,ha,hb,hc',hd⟩ := common_multiple hi hc hp hf
    (fun i h => reflected_pair (hf i h) (hx i h) (hy i h))
  simp only [reflect] at ha hb hc' hd
  refine ⟨z,?_,ha,hb,hc',hd⟩
  have hh (a b : ℂ) (hn : a≠0) (hu : conj b=z*a) (hv : conj a=z*b) : ‖z‖=1 := by
    have h : ‖a‖=‖z‖^2*‖a‖ := by
      calc
        ‖a‖ = ‖z‖*‖b‖ := by rw [←norm_mul,←hv,norm_conj]
        _ = ‖z‖*(‖z‖*‖a‖) := by rw [←norm_mul z a,←hu,norm_conj]
        _ = _ := by ring
    have h₁ := mul_right_cancel₀ (norm_ne_zero_iff.mpr hn) (h.symm.trans (one_mul _).symm)
    nlinarith [norm_nonneg z]
  rcases hp.top with h|h
  · exact hh _ _ h ha hd
  exact hh _ _ h hb hc'

theorem Chart.mirrors (d : Chart T x y m F G) (hc : 2<T.card) : Mirror F ∧ Mirror G := by
  have hm : 0<2*m := by obtain ⟨a,ha⟩ := d.odd;omega
  have hu (i) (h : i∈T) := roots_unit hm (d.hx i h)
  have hv (i) (h : i∈T) := roots_unit hm (d.hy i h)
  have hj : Set.InjOn (fun i => x i^(m+2)) ↑T := fun _ hi _ hj e =>
    d.hi hi hj (Polar.injective_power hm (twice_coprime d.odd) (d.hx _ hi) (d.hx _ hj) e)
  exact ⟨mirror_of_three d.hi hc d.proper d.holds hu hv,
    mirror_of_three hj hc d.moved d.power (fun i h => by rw [norm_pow,hu i h,one_pow])
      (fun i h => by rw [norm_pow,hv i h,one_pow])⟩

theorem mirror_norm (hf : Mirror F) (hg : Mirror G) (hs : Sign s) (ht : Sign t) :
    ‖foot F G t‖=‖head F G s t‖ := by
  obtain ⟨u,hu,hd,_,hb,_⟩ := hf
  obtain ⟨v,hv,hd',_,hb',_⟩ := hg
  have hn : ‖t‖=1 := by rcases ht with rfl|rfl <;> simp
  have hn' : ‖s‖=1 := by rcases hs with rfl|rfl <;> simp
  have h : conj (foot F G t)=(-t*u^2*v)*(F.a^2*G.c-G.a*t*F.c^2) := by
    unfold foot
    rw [map_sub,map_mul,map_mul,map_mul,map_pow,map_pow,hb,hd',hb',hd]
    rcases ht with rfl|rfl <;> norm_num <;> ring
  rw [←norm_conj,h,head,norm_mul,norm_mul (-t*u^2),norm_mul (-t),norm_neg,norm_pow,
    hu,hv,hn,norm_mul s,hn',one_pow,one_mul,one_mul]

end Fu

end Directions.BandGap.Lift
