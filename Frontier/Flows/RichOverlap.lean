/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.RichCore

/-!
# Popular reverse quotients in a set with small forward quotient set
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Rich

variable {N K L M C B n r t s : ℕ}

open Dilations

namespace Quotients

variable {G : Type*} [Group G] {X Y D S U A F H : Finset G} {x y z u v : G} {i : G × G}

def reverseQuot (e : G × G) := e.1⁻¹*e.2

def popular (A : Finset G) (C : ℕ) :=
  ((A ×ˢ A).image reverseQuot).filter fun h => A.card ≤ C * freq (A ×ˢ A) reverseQuot h

theorem popular_inverse (hu : u ∈ popular A C) : u⁻¹ ∈ popular A C := by
  obtain ⟨he,hc⟩ := mem_filter.mp hu
  obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp he
  obtain ⟨ha,hb⟩ := mem_product.mp hab
  refine mem_filter.mpr ⟨mem_image.mpr ⟨(b,a),mem_product.mpr ⟨hb,ha⟩,by simp [reverseQuot]⟩,
    hc.trans (Nat.mul_le_mul_left _ ?_)⟩
  apply card_le_card_of_injOn Prod.swap
  · rintro ⟨x,y⟩ h
    obtain ⟨h,he⟩ := mem_filter.mp h
    obtain ⟨hx,hy⟩ := mem_product.mp h
    refine mem_filter.mpr ⟨mem_product.mpr ⟨hy,hx⟩,?_⟩
    rw [←he]
    simp [reverseQuot]
  exact Prod.swap_injective.injOn

theorem reverse_energy (A : Finset G) :
    energy (A ×ˢ A) quotient ≤ energy (A ×ˢ A) reverseQuot := by
  let send := fun t : (G × G) × G × G => ((t.1.1,t.2.1),(t.1.2,t.2.2))
  apply card_le_card_of_injOn send
  · rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ ht
    obtain ⟨hx,hy,he⟩ := eq_mem.mp ht
    obtain ⟨ha,hb⟩ := mem_product.mp hx
    obtain ⟨hc,hd⟩ := mem_product.mp hy
    refine eq_mem.mpr ⟨mem_product.mpr ⟨ha,hc⟩,mem_product.mpr ⟨hb,hd⟩,?_⟩
    change a/b = c/d at he
    change a⁻¹*c = b⁻¹*d
    rw [(div_eq_iff_eq_mul.mp he.symm),div_eq_mul_inv,mul_assoc,inv_mul_cancel_left]
  intro x _ y _ he
  simp only [send,Prod.mk.injEq] at he
  exact Prod.ext (Prod.ext he.1.1 he.2.1) (Prod.ext he.1.2 he.2.2)

theorem many_reverse (hn : 0 < A.card) (hk : (A/A).card ≤ K*A.card) :
    A.card^3 ≤ K*energy (A ×ˢ A) reverseQuot := by
  have hs : (A ×ˢ A).image quotient ⊆ A/A :=
    image_subset_iff.mpr (fun _ h => div_mem_div (mem_product.mp h).1 (mem_product.mp h).2)
  have h := (image_bound (A ×ˢ A) quotient).trans
    (Nat.mul_le_mul ((card_le_card hs).trans hk) (reverse_energy A))
  rw [card_product] at h
  apply Nat.le_of_mul_le_mul_left _ hn
  linarith only [h]

theorem reverse_freq (A : Finset G) (u : G) : freq (A ×ˢ A) reverseQuot u ≤ A.card := by
  apply card_le_card_of_injOn Prod.fst
  · intro i hi; exact (mem_product.mp (mem_filter.mp hi).1).1
  intro i hi j hj he
  have ht : i.1⁻¹*i.2=j.1⁻¹*j.2 := (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
  exact Prod.ext he (mul_left_cancel ((congrArg (·⁻¹*i.2) he.symm).trans ht))

def slice (A H : Finset G) (a : G) := A.filter fun b => a⁻¹*b ∈ H

theorem many_slice (hn : 0<A.card) (hk : (A/A).card ≤ K*A.card) :
    ∃ a ∈ A, A.card ≤ 2*K*(slice A (popular A (2*K)) a).card := by
  let V := A ×ˢ A
  let S := popular A (2*K)
  have h₁ (i) (hi : i ∈ V) : 2*K*freq V reverseQuot (reverseQuot i) ≤
      A.card+2*K*A.card*(if reverseQuot i ∈ S then 1 else 0) := by
    split
    · simpa using (Nat.mul_le_mul_left (2*K) (reverse_freq A (reverseQuot i))).trans
        (Nat.le_add_left (2*K*A.card) A.card)
    next h =>
      have hu := mem_image_of_mem reverseQuot hi
      exact (le_of_not_ge (fun hh => h (mem_filter.mpr ⟨hu,hh⟩))).trans (Nat.le_add_right ..)
  have h₂ := sum_le_sum h₁
  rw [sum_add_distrib,←mul_sum,←mul_sum,←energy_sum,sum_const,smul_eq_mul] at h₂
  have h₃ : (∑ i ∈ V, if reverseQuot i ∈ S then 1 else 0 : ℕ) =
      ∑ x ∈ A, (slice A S x).card := by
    rw [sum_product]
    exact sum_congr rfl (fun _ _ => (card_as_sum _ _).symm)
  rw [h₃,card_product] at h₂
  have he : A.card^3 ≤ K*energy V reverseQuot := many_reverse hn hk
  apply exists_le_of_sum_le (card_pos.mp hn)
  rw [sum_const,smul_eq_mul,←mul_sum]
  apply Nat.le_of_mul_le_mul_left _ hn
  linarith only [he,h₂]

end Quotients

end Directions.BandGap.Lift.Rich
