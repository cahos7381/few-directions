/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Torsion.FuMirrorScale
public import Lift30.Torsion.FuSeventh

/-!
# A quartic completed from three roots, including a repeated fourth root
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace Fu
open _root_.Directions.Torsion
open scoped ComplexConjugate

variable {U V A : Finset ℂ} {z w s t : ℂ} {F G : Form} {m : ℕ}

open Polynomial

theorem triple_factor (P : ℂ[X]) (hd : P.natDegree≤4) (hc : U.card=3) (hn : 0∉U)
    (hu : ∀ i∈U,P.eval i=0) (hv : P.eval 0=P.coeff 4*(z*∏ i∈U,i)) (a : ℂ) :
    P.eval a=P.coeff 4*((a-z)*∏ i∈U,(a-i)) := by
  let Q := (X-C z)*(∏ i∈U,(X-C i))
  have hq : Q.natDegree≤4 ∧ Q.coeff 4=1 := by
    unfold Q
    obtain ⟨i,j,k,h₁,h₂,h₃,rfl⟩ := card_eq_three.mp hc
    simp only [prod_insert (show i∉({j,k}:Finset ℂ) by simp [h₁,h₂]),
      prod_insert (show j∉({k}:Finset ℂ) by simp [h₃]),prod_singleton]
    constructor
    · compute_degree
    compute_degree!
  have hzero (i) (hi : i∈U) : Q.eval i=0 := by
    unfold Q
    rw [eval_mul,eval_prod,prod_eq_zero hi (by simp),mul_zero]
  have hconst : Q.eval 0=z*∏ i∈U,i := by
    have hi (i : ℂ) : (0:ℂ)-i=(-1)*i := by ring
    simp only [Q,eval_prod,eval_sub,eval_X,eval_C,eval_mul,hi]
    rw [prod_mul_distrib,prod_const,hc]
    norm_num
  let R := P-C (P.coeff 4)*Q
  have hr : R.natDegree≤4 := (natDegree_sub_le ..).trans
    (max_le hd ((natDegree_C_mul_le ..).trans hq.1))
  have hl : R.coeff 4=0 := by simp only [R,coeff_sub,coeff_C_mul,hq.2,mul_one,sub_self]
  have ht : (insert (0:ℂ) U).card=4 := by rw [card_insert_of_notMem hn,hc]
  have hh (i) (h : i∈insert (0:ℂ) U) : R.eval (id i)=0 := by
    simp only [R,id_eq,eval_sub,eval_mul,eval_C]
    rcases mem_insert.mp h with rfl|hi
    · rw [hv,hconst,sub_self]
    rw [hu i hi,hzero i hi,mul_zero,sub_zero]
  have H := fourth_product R Function.injective_id.injOn ht hr hh a
  rw [hl,zero_mul] at H
  simpa only [R,Q,eval_sub,eval_mul,eval_C,eval_X,eval_prod,sub_eq_zero] using H

structure Fourth (F G : Form) (s t : ℂ) (U : Finset ℂ) (z : ℂ) : Prop where
  card : U.card=3
  unit : ‖z‖=1
  lead : head F G s t≠0
  prod : foot F G t=head F G s t*(z*∏ i∈U,i)
  factor : ∀ a : ℂ, (quartic F (G.scale s t)).eval a=
    head F G s t*((a-z)*∏ i∈U,(a-i))

theorem Chart.fourth (d : Chart A id (value F) m F G) (hs : Sign s) (ht : Sign t)
    (hc : (cell A id (value F) m s t).card=3) :
    ∃ z, Fourth F G s t (cell A id (value F) m s t) z := by
  let U := cell A id (value F) m s t
  have hu : U⊆A := fun _ h => (mem_cell.mp h).1
  have ha : 2<A.card := by have := card_le_card hu; change U.card=3 at hc;omega
  have hm : 0<2*m := by obtain ⟨k,hk⟩ := d.odd;omega
  have hv (i) (h : i∈U) : ‖i‖=1 := roots_unit hm (d.hx i (hu h))
  have hn : 0∉U := fun h => unit_ne (hv _ h) rfl
  have hw : ‖∏ i∈U,i‖=1 := by rw [norm_prod,prod_congr rfl hv,prod_const_one]
  have he (i) (h : i∈U) : (quartic F (G.scale s t)).eval i=0 :=
    quartic_root (d.holds i (hu h)) (d.transformed h)
  obtain ⟨hf,hg⟩ := d.mirrors ha
  have hr := mirror_norm hf hg hs ht
  have hl : head F G s t≠0 := by
    intro h
    have hp := quartic_nonzero d.proper d.mixed (scale_proper d.moved hs.ne ht.ne)
    have hx (i) (h' : i∈insert (0:ℂ) U) : (quartic F (G.scale s t)).eval i=0 := by
      rcases mem_insert.mp h' with rfl|h'
      · rw [quartic_foot]
        exact norm_eq_zero.mp (by rw [hr,h,norm_zero])
      exact he i h'
    have ht' : (insert (0:ℂ) U).card=4 :=
      by rw [card_insert_of_notMem hn]; exact congrArg (·+1) hc
    have hh := (weighted_product _ hp (quartic_degree ..) (empty_subset _) hx
      (by simp)).2 (by rw [ht',card_empty])
    exact hh.1 (by rw [quartic_head,h])
  let z := foot F G t/(head F G s t*(∏ i∈U,i))
  have hz : ‖z‖=1 := by
    rw [show z=_ from rfl,norm_div,hr,norm_mul,hw,mul_one,div_self (norm_ne_zero_iff.mpr hl)]
  have hp : foot F G t=head F G s t*(z*∏ i∈U,i) := by
    rw [mul_left_comm,mul_comm z]
    unfold z
    field_simp [hl,unit_ne hw]
  refine ⟨z,hc,hz,hl,hp,fun a => ?_⟩
  rw [triple_factor _ (quartic_degree ..) hc hn he (z:=z)
    (by rw [quartic_foot,quartic_head,hp]),quartic_head]

end Fu

end Directions.BandGap.Lift
