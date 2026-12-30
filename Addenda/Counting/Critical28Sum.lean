module

public import Addenda.Counting.Critical28Rows

/-!
# Summation of the critical-square bounds
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions
namespace Bands

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Petals Turn.Shapes
variable {P Q S T X Y : Finset ℂ} {F : PlaneMap} {h m n r k : ℕ}
    {x y z a b c u v t d : ℂ}

open Turn.Rim Corona
variable {L : ℕ} {G : PlaneMap}


namespace Critical

variable {A B C U V E W : Finset ℂ} {q p j : ℕ}

theorem triples (q : ℕ) :
    ∑ h∈range (3*(q+1)), (2:ℕ)^(q+4-h/3) ≤ 96*2^q := by
  induction q with
  | zero => decide
  | succ q ih =>
    rw [show 3*(q+1+1)=3+3*(q+1) by omega,sum_range_add]
    have he : (∑ h∈range 3,(2:ℕ)^(q+1+4-h/3))=3*2^(q+1+4) := by
      rw [←smul_eq_mul,←card_range 3,←sum_const]
      exact sum_congr rfl fun h hh => by have := mem_range.mp hh;rw [card_range,show h/3=0 by omega,Nat.sub_zero]
    have hf (h : ℕ) : q+1+4-(3+h)/3=q+4-h/3 := by omega
    simp only [he,hf,pow_add,pow_one]
    omega

theorem tail_weight (k : ℕ) :
    ∑ h∈range k,(if k-k/3≤h then (2:ℕ)^(k-h+3) else 0) ≤ 16*2^(k/3) := by
  let q := k/3
  have hq : q=k/3 := rfl
  let f (h : ℕ) := if k-k/3≤h then (2:ℕ)^(k-h+3) else 0
  change (∑ h∈range k, f h) ≤ _
  have he : (∑ h∈range k, f h)= (∑ h∈range (k-q), f h)+∑ j∈range q,f (k-q+j) :=
    by simpa only [Nat.sub_add_cancel (by omega : q≤k)] using sum_range_add f (k-q) q
  have hz : ∑ h∈range (k-q), f h=0 := by
    apply sum_eq_zero
    intro h hh
    have := mem_range.mp hh
    exact ite_eq_right (by omega)
  rw [he,hz,zero_add,←sum_range_reflect]
  have hm : ∑ j∈range q,f (k-q+(q-1-j))=∑ j∈range q,(2:ℕ)^j*16 := by
    apply sum_congr rfl
    intro j hj
    have := mem_range.mp hj
    unfold f
    rw [ite_eq_left (by omega),show k-(k-q+(q-1-j))+3=j+4 by omega,pow_add]
    rfl
  rw [hm,←sum_mul,Nat.geomSum_eq (by decide : 2≤2),mul_comm 16,hq]
  omega

theorem sum_weight (k : ℕ) : ∑ h∈range k,weight k h ≤ 112*2^(k/3) := by
  simp only [weight,sum_add_distrib]
  have hsub : range k⊆range (3*(k/3+1)) := range_mono (by omega)
  have he := (sum_le_sum_of_subset_of_nonneg (f:=fun h => (2:ℕ)^(k/3+4-h/3)) hsub
    (fun _ _ _ => Nat.zero_le _)).trans (triples (k/3))
  have := tail_weight k
  omega

theorem residual (ht : UnitSet T) (hr : RigidChoice T) (hw : 2*k=T.card+1)
    (hk : 2≤k) (hn : ¬Punctured T k) :
    (catalogue T).card≤112*2^(k/3) := by
  have ho : Odd T.card := ⟨k-1,by omega⟩
  by_cases hl : ∃ A, Solution A T ∧ LongRun A
  · obtain ⟨A,f,h⟩ := hl
    exact (h.few f (by have := f.width;omega) (fun _ hx => (in_catalogue ht ho).mp hx)).trans
      ((show 2≤112 by decide).trans (Nat.le_mul_of_pos_right _ (by positivity)))
  let I := (range k).filter (2≤·)
  have hm : catalogue T⊆I.biUnion (row T) := by
    intro A hA
    have f := (in_catalogue ht ho).mp hA
    have hp : A.card=k := by have := f.width;omega
    rcases decomposition f hr (by omega) (by rwa [hp]) with g|⟨h,hh,b,s,he⟩
    · exact False.elim (hl ⟨_,f,g⟩)
    have ht' := s.low.many
    have hx := Nat.mul_le_mul_right h ht'
    have hv := s.low.cost
    exact mem_biUnion.mpr ⟨h,mem_filter.mpr ⟨mem_range.mpr (by omega),hh⟩,
      (in_row ht ho).mpr ⟨f,b,s,he⟩⟩
  refine (card_le_card hm).trans (card_biUnion_le.trans ((sum_le_sum ?_).trans
    ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)).trans
      (sum_weight k))))
  intro h hh
  exact row_weight ht hr hw (mem_filter.mp hh).2 (mem_range.mp (mem_filter.mp hh).1)

end Critical

end Bands
end Directions
