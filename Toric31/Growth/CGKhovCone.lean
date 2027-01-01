/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Growth.CGKhovCounts

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Counting a translated orthant with finitely many orthants removed. -/

namespace ComplexGap

namespace Khovanskii

open TaperD
open scoped Topology Pointwise

open Polynomial

variable {d n : ℕ}

def standard (a : Word d) (E : Finset (Word d)) (n : ℕ) :=
  (words d n).filter (fun b => a≤b ∧ ∀ c∈E,¬c≤b)

theorem card_orthant (a : Word d) (hn : weight a≤n) :
    (standard a ∅ n).card=(n-weight a+d).choose d := by
  have he : standard a ∅ n=(words d (n-weight a)).image (·+a) := by
    ext b
    simp only [standard,mem_filter,mem_words,notMem_empty,IsEmpty.forall_iff,
      implies_true,and_true,mem_image]
    change weight b=n ∧ a≤b ↔ ∃ x,weight x=n-weight a ∧ x+a=b
    constructor
    · rintro ⟨hb,hl⟩
      have hh : b-a+a=b := by
        funext i
        exact Nat.sub_add_cancel (hl i)
      refine ⟨b-a,?_,hh⟩
      have hs := weight_add (b-a) a
      rw [hh,hb] at hs
      rw [hs,Nat.add_sub_cancel]
    rintro ⟨x,hx,rfl⟩
    exact ⟨by rw [weight_add,hx,Nat.sub_add_cancel hn],fun i => Nat.le_add_left _ _⟩
  rw [he,card_image_of_injective _ (add_left_injective _),card_words]

theorem partition (E : Finset (Word d)) (a b : Word d) (n : ℕ) :
    (standard a E n).card=(standard a (insert b E) n).card+(standard (a⊔b) E n).card := by
  have he : standard a E n=standard a (insert b E) n ∪ standard (a⊔b) E n := by
    ext x
    simp only [standard,mem_filter,mem_union,forall_mem_insert,sup_le_iff]
    tauto
  rw [he,card_union_of_disjoint]
  apply disjoint_left.mpr
  intro x hx hy
  exact (mem_filter.mp hx).2.2 b (mem_insert_self ..)
    (sup_le_iff.mp (mem_filter.mp hy).2.1).2

theorem standard_poly (F : Type*) [Field F] [CharZero F] (E : Finset (Word d)) (a : Word d) :
    ∃ P : F[X], ∀ᶠ n : ℕ in atTop, ((standard a E n).card:F)=P.eval (n:F) := by
  induction E using Finset.induction_on generalizing a with
  | empty =>
    refine ⟨C (d.factorial:F)⁻¹ * (ascPochhammer F d).comp (X-C (weight a:F)+1),?_⟩
    filter_upwards [eventually_ge_atTop (weight a)] with n hn
    have hp : (d.factorial:F)≠0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos d).ne'
    rw [card_orthant a hn,eval_mul,eval_C,eval_comp,eval_add,eval_sub,eval_X,eval_C,
      eval_one,←Nat.cast_sub hn,←Nat.cast_succ,ascPochhammer_nat_eq_natCast_ascFactorial,
      Nat.ascFactorial_eq_factorial_mul_choose,Nat.cast_mul,inv_mul_cancel_left₀ hp]
  | @insert b E _ ih =>
    obtain ⟨P,hP⟩ := ih a
    obtain ⟨Q,hQ⟩ := ih (a⊔b)
    refine ⟨P-Q,?_⟩
    filter_upwards [hP,hQ] with n hn hm
    rw [eval_sub,←hn,←hm,partition E a b,Nat.cast_add,add_sub_cancel_right]

end Khovanskii

end ComplexGap

end Directions.Critical
