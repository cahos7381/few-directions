module

public import Lift30.Background.Results.JamisonRootRigidity

/-!
# An averaging formula for projections of a finite translational partition
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Shell.Flow

open scoped Classical Pointwise
open Multiplicative
variable {G : Type*} [AddCommGroup G] {A B : Finset G} {x y z a b c : G}
  {n k l p i j N r : ℕ} {C : Set (Grid r)} {D : Set (Space r p)}
def indicator (B : Finset G) (x : G) : ℤ := if x∈B then 1 else 0

def marked (B : Finset G) : FieldFn (Multiplicative G) := fun x => indicator B (toAdd x)

theorem marked_sum (A B : Finset G) (k : ℕ) (x : G) :
    scan (A.image ofAdd) k (marked B) (ofAdd x)=∑ a∈A, indicator B (x-k • a) := by
  rw [scan_apply,sum_image ofAdd.injective.injOn]
  rfl

theorem partitionBy.mark {A B : Finset G} (h : partitionBy A B) (h₀ : 0∈A) :
    Perfect (A.image ofAdd) (marked B) := by
  refine ⟨mem_image_of_mem ofAdd h₀,fun z => ?_,?_⟩
  · unfold marked indicator
    split <;> decide
  funext x
  obtain ⟨x,rfl⟩ := ofAdd.surjective x
  rw [marked_sum]
  obtain ⟨a,⟨ha,hb⟩,hu⟩ := h x
  rw [sum_eq_single_of_mem a ha]
  · rw [indicator,one_smul,ite_eq_left hb]
  intro b h₁ h₂
  rw [indicator,one_smul,ite_eq_right (fun hh => h₂ (hu _ ⟨h₁,hh⟩))]

variable (h : partitionBy A B) (h₀ : 0∈A) (hA : A.card=p)
include h h₀ hA

theorem partitionBy.every [Fact p.Prime] {k : ZMod p} (hk : k≠0) (x : G) :
    (∑ a∈A, indicator B (x-k.val • a))=1 := by
  rw [←marked_sum]
  have ho : 0<k.val := Nat.pos_of_ne_zero ((ZMod.val_ne_zero k).mpr hk)
  have hd : Nat.Coprime k.val (A.image ofAdd).card := by
    rw [card_image_of_injective _ ofAdd.injective,hA,Nat.coprime_comm,
      (Fact.out : Nat.Prime p).coprime_iff_not_dvd]
    exact Nat.not_dvd_of_pos_of_lt ho (ZMod.val_lt k)
  exact congrFun ((h.mark h₀).dilate ho hd) _

omit h h₀ hA in
theorem weighted [Fintype G] (w : G → ℤ) (y : G) (B : Finset G) :
    ∑ x, indicator B (x-y)*w x=∑ b∈B, w (b+y) := by
  calc
    _=∑ b, indicator B b*w (b+y) := by
      symm
      exact Fintype.sum_equiv (Equiv.addRight y) _ _ (fun x => by
        change _=indicator B (x+y-y)*w (x+y)
        rw [add_sub_cancel_right])
    _=_ := by
      simp only [indicator,ite_mul,one_mul,zero_mul,sum_ite_mem,univ_inter]

theorem partitionBy.weights [Fintype G] [Fact p.Prime] {k : ZMod p}
    (hk : k≠0) (w : G → ℤ) :
    (∑ a∈A, ∑ b∈B, w (b+k.val • a))=∑ x, w x := by
  simp_rw [←weighted w _ B]
  rw [sum_comm]
  simp_rw [←sum_mul,h.every h₀ hA hk,one_mul]

end Shell.Flow

end Directions
