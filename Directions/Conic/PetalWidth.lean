module

public import Directions.Conic.PetalRun

/-!
# Sizes of runs of full regular polygons
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Petals

open scoped Classical Pointwise
open Wiring Turn Phase Shapes
variable {P Q R S V W : Finset ℂ} {F L : PlaneMap} {A B C X Y H : Finset ℂˣ}
    {s t d x y z v w : ℂˣ} {a b : ℝ} {g p q u : ℂ}
    {i j k l n h m r N : ℕ}


theorem block_card (hh : IsFiniteSubgroup H) (x d : ℂˣ) (k : ℕ) :
    (block H x d k).card=(arc (power H.card d) k).card*H.card := by
  let C := (range k).image (fun i => d^i*x)
  have he : phases H.card C=(arc (power H.card d) k).image (· * power H.card x) := by
    simp only [phases,C,arc,image_image,Function.comp_def,map_mul,map_pow]
  rw [block,phases_card hh]
  change (phases H.card C).card * _=_
  rw [he,card_image_of_injective _ (mul_left_injective₀ (power_ne _ _))]

theorem width_exact (hh : IsFiniteSubgroup H) (hx : x∈starts X d)
    (he : X=block H x d k) : X.card=k*H.card := by
  have hd : Distinct (power H.card d) k := by
    intro j hj hjk h
    have hi : d^j∈H := by
      have hw : power H.card (d^j)=power H.card 1 := by rw [map_pow,h,map_one]
      simpa using (power_eq hh).mp hw
    have hz : x/d ∈ translate (d^(j-1)*x) H := by
      refine mem_translate_iff.mpr ⟨_,hh.inv_mem hi,?_⟩
      nth_rw 2 [show j=j-1+1 by omega]
      rw [pow_succ,mul_inv_rev]
      simp [div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]
    exact (mem_filter.mp hx).2 (he.symm.subset (mem_block.mpr ⟨_,by omega,hz⟩))
  rw [he,block_card hh,hd.card (power_ne _ _) le_rfl]

namespace Completion
variable (o : Completion A H X)
include o

theorem run (hc : Crosses (A*A) s d) (hb : H.card<(A*A).card)
    (hl : (starts X d).card<2*H.card) : ∃ x∈X, ∃ k, 2≤k ∧ X=block H x d k ∧
      X.card=k*H.card ∧ (A*A).card=(2*k-1)*H.card := by
  obtain ⟨x,hx⟩ := o.starts_pos hc hb
  obtain ⟨k,hk,he,hr⟩ := first_gap hx
  have hf := o.span hc hb hx hl hk he hr
  have hw := width_exact o.group hx hf
  have h₁ := o.balance
  have h₂ : 2≤k := by
    by_contra! hh
    rw [show k=1 by omega,one_mul] at hw
    omega
  refine ⟨x,(mem_filter.mp hx).1,k,h₂,hf,hw,?_⟩
  rw [Nat.sub_mul,one_mul,mul_assoc,←hw]
  omega

end Completion

end Turn.Petals

end Directions
