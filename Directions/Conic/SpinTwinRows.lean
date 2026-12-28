module

public import Directions.Conic.SpinTwinCodes

/-!
# An antipodal endpoint pair accounts for both unmatched points
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn

open scoped Classical Pointwise
open Wiring Wiring.Local Grid Phase
variable {P Q V X S : Finset ℂ} {A : Finset ℂˣ} {s t v u : ℂˣ}
variable {x y z g p q w : ℂ} {a b c : ℝ} {i j k n m h r l : ℕ} {F G L : PlaneMap}

theorem cross_hot (hg : IsPrimitiveRoot g (2*h)) (hh : k≤h) (hr : r<k)
    (hx : x∈loose (pairedArc g k) (g^(h+r))) :
    ∃ i<k, r < i ∧ (g^i=x ∨ -(g^i)=x) := by
  obtain ⟨hx,hn⟩ := mem_filter.mp hx
  obtain ⟨i,hi,he⟩ := mem_paired.mp hx
  refine ⟨i,hi,?_,he⟩
  by_contra! hu
  apply hn
  have h₁ := power_separate hg (show i<h by omega) (show r-i<h by omega)
  rw [pow_add,half_neg hg (by omega),neg_one_mul,show g^r=g^i*g^(r-i) by
    rw [←pow_add,Nat.add_sub_of_le hu]]
  rcases he with rfl|rfl
  · exact ⟨_,mem_paired.mpr ⟨r-i,by omega,.inr rfl⟩,h₁,mul_neg ..⟩
  exact ⟨_,mem_paired.mpr ⟨r-i,by omega,.inl rfl⟩,by
    intro he;exact h₁ (by rw [←he,neg_neg]),neg_mul ..⟩

theorem cross_rows (hg : IsPrimitiveRoot g (2*h)) (hk : 3≤k) (hh : k≤h) :
    (loose (pairedArc g k) (g^(h+(k-2)))).card+
    (loose (pairedArc g k) (g^(h+(k-2)+1))).card≤2 := by
  have hs : loose (pairedArc g k) (g^(h+(k-2))) ⊆ {g^(k-1),-(g^(k-1))} := by
    intro x hx
    obtain ⟨i,hi,ht,he⟩ := cross_hot hg hh (by omega) hx
    rw [mem_insert,mem_singleton,←show i=k-1 by omega]
    exact he.imp Eq.symm Eq.symm
  have ht : loose (pairedArc g k) (g^(h+(k-2)+1))=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    rw [add_assoc] at hx
    obtain ⟨i,hi,hj,-⟩ := cross_hot hg hh (by omega) hx
    omega
  rw [ht,card_empty,add_zero]
  exact (card_le_card hs).trans card_le_two

end Turn

end Directions
