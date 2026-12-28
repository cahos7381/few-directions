module

public import Directions.Conic.JetRigid

/-!
# Full quotient groups from one point with uniformly large overlaps
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Branch

open scoped Pointwise Classical
open Energy
variable {G : Type*} [CommGroup G] [DecidableEq G] {A H : Finset G} {x y z : G}
  {P : Finset ℂ} {n m h : ℕ}


theorem inverse (hx : x ∈ A / A) : x⁻¹ ∈ A / A := by
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_div.mp hx
  rw [inv_div]
  exact div_mem_div hb ha

theorem self (ha : 1 ∈ A) : 1 ∈ A / A := by
  simpa using div_mem_div ha ha

theorem product (h : A.card < r A x + r A y) : x * y ∈ A / A := by
  let B := A ∩ translate x A
  let C := A ∩ translate y⁻¹ A
  have hb : B.card = r A x := rfl
  have hc : C.card = r A y := r_inv A y
  have ha : (B ∪ C).card ≤ A.card :=
    card_le_card (union_subset inter_subset_left inter_subset_left)
  have hi := card_inter_add_card_union B C
  obtain ⟨a,hab⟩ := card_pos.mp (show 0 < (B ∩ C).card by omega)
  obtain ⟨hx,hy⟩ := mem_inter.mp hab
  have hp := mem_translate_inv.mp (mem_inter.mp hx).2
  have hq := mem_translate_inv.mp (mem_inter.mp hy).2
  rw [inv_inv] at hq
  refine mem_div.mpr ⟨_,hq,_,hp,?_⟩
  rw [mul_div_mul_right_eq_div,div_inv_eq_mul,mul_comm]

theorem pivot_subgroup (h1 : 1 ∈ A)
    (hl : ∀ x ∈ A / A, A.card ≤ 2 * r A x)
    (hh : ∀ a ∈ A, A.card < 2 * r A (a / y)) :
    IsFiniteSubgroup (A / A) := by
  refine ⟨self h1,?_,inverse⟩
  intro u v hu hv
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_div.mp hv
  have hz : u * (a/y) ∈ A/A := product (by have := hl u hu;have := hh a ha;omega)
  have ht := hh b hb
  rw [← r_inv,inv_div] at ht
  rw [show u * (a/b) = u * (a/y) * (y/b) by rw [mul_assoc,div_mul_div_cancel]]
  exact product (by have := hl _ hz;omega)

theorem div_size (h1 : 1 ∈ A)
    (hl : ∀ x ∈ A/A, A.card ≤ 2 * r A x) :
    (A/A).card + 1 ≤ 2 * A.card := by
  have h := sum_erase_add (A/A) (r A) (self h1)
  rw [sum_r,show r A 1 = A.card by simp [r]] at h
  have hs : ∑ _d ∈ (A/A).erase 1, A.card ≤ ∑ d ∈ (A/A).erase 1, 2 * r A d :=
    sum_le_sum fun d hd => hl _ (mem_erase.mp hd).2
  rw [sum_const,smul_eq_mul,← mul_sum] at hs
  have hc := card_erase_add_one (self h1)
  have h0 := card_pos.mpr (show A.Nonempty from ⟨_,h1⟩)
  apply Nat.le_of_mul_le_mul_right _ h0
  rw [← hc]
  nlinarith

theorem div_dense (h1 : 1 ∈ A) (hn : 4 ≤ A.card)
    (hl : ∀ x ∈ A/A, A.card + 1 ≤ 2 * r A x) :
    (A/A).card + 2 < 2 * A.card := by
  have h := sum_erase_add (A/A) (r A) (self h1)
  rw [sum_r,show r A 1 = A.card by simp [r]] at h
  have hs : ∑ _d ∈ (A/A).erase 1, (A.card+1) ≤ ∑ d ∈ (A/A).erase 1, 2 * r A d :=
    sum_le_sum fun d hd => hl _ (mem_erase.mp hd).2
  rw [sum_const,smul_eq_mul,← mul_sum] at hs
  have hc := card_erase_add_one (self h1)
  rw [← hc]
  by_contra! he
  nlinarith

theorem pivot_dense (hn : 4 ≤ A.card)
    (hl : ∀ x ∈ A/A, A.card ≤ 2 * r A x)
    (hy : y ∈ A) (hh : ∀ a ∈ A, A.card + 2 ≤ 2 * r A (a/y)) :
    (A/A).card + 2 < 2 * A.card := by
  let B := translate y⁻¹ A
  have hb : B ⊆ A/A := quot_subset A y hy
  have hc : B.card = A.card := card_translate ..
  have h1 : 1 ∈ B := mem_translate_iff.mpr ⟨y,hy,inv_mul_cancel _⟩
  have h : ∑ _d ∈ B.erase 1, (A.card+2) ≤ ∑ d ∈ B.erase 1, 2 * r A d := by
    apply sum_le_sum
    intro d hd
    obtain ⟨a,ha,rfl⟩ := mem_translate_iff.mp (mem_erase.mp hd).2
    rw [mul_comm y⁻¹,← div_eq_mul_inv]
    exact hh a ha
  have ht : ∑ _d ∈ ((A/A) \ B), A.card ≤ ∑ d ∈ ((A/A) \ B), 2 * r A d :=
    sum_le_sum fun d hd => hl _ (mem_sdiff.mp hd).1
  rw [sum_const,smul_eq_mul,← mul_sum] at h ht
  have hB := sum_erase_add B (r A) h1
  rw [show r A 1 = A.card by simp [r]] at hB
  have hsum := sum_sdiff hb (f := r A)
  rw [sum_r] at hsum
  have he := card_erase_add_one h1
  have hu := card_sdiff_add_card_eq_card hb
  rw [← hu]
  by_contra! he'
  nlinarith

end Branch

end Directions
