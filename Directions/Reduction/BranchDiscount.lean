module

public import Directions.Reduction.BranchPivot

/-!
# Unrepresented squares discount the largest product multiplicities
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


def rows (A : Finset G) (z : G) := A.filter fun a => z ∈ translate a A
def sqrow (A : Finset G) (x : G) := A.filter fun a => a*a = x*x

theorem row_mem : x ∈ rows A z ↔ x ∈ A ∧ z / x ∈ A := by
  simp only [rows,mem_filter,mem_translate_inv,div_eq_mul_inv,mul_comm]

theorem halved (hmiss : x*x ∈ missing A) (z : G) :
    s A z + r A (z/(x*x)) ≤ A.card + (sqrow A x).card := by
  let X := rows A z
  let Y := A ∩ translate (z/(x*x)) A
  have hlo : (X ∩ Y).card ≤ (sqrow A x).card := by
    apply card_le_card_of_injOn (fun a => z/a)
    · intro a ha
      obtain ⟨hx,hy⟩ := mem_inter.mp ha
      have h1 := (row_mem.mp hx).2
      have h2 := mem_translate_inv.mp (mem_inter.mp hy).2
      have he : z/a * ((z/(x*x))⁻¹ * a) = x*x := by
        rw [inv_div, mul_comm (x*x/z), ← mul_assoc, div_mul_cancel, mul_div_cancel]
      have ht := eq_of_missing h1 h2 (by rw [he];exact hmiss)
      exact mem_filter.mpr ⟨h1,by rw [← ht] at he;exact he⟩
    · intro a _ b _ h
      exact div_right_inj.mp h
  have hle : (X ∪ Y).card ≤ A.card := card_le_card (union_subset (filter_subset ..)
    inter_subset_left)
  have h := card_inter_add_card_union X Y
  change X.card + Y.card ≤ _
  omega

theorem bound (hsq : SquareBound G) (x : G) (A : Finset G) : (sqrow A x).card ≤ 2 :=
  hsq _ (x*x) fun _ ha => (mem_filter.mp ha).2

theorem ratio_mem (ha : x ∈ rows A z) : z/(x*x) ∈ A/A := by
  obtain ⟨hx,hy⟩ := row_mem.mp ha
  rw [← div_div]
  exact div_mem_div hy hx

theorem s_cap (hsq : SquareBound G) (hall : ∀ x ∈ A, x*x ∈ missing A)
    (hm : 2*(restricted A).card+4 ≤ 3*A.card) (hz : z ∈ restricted A) :
    2*s A z ≤ A.card + 4 := by
  obtain ⟨x,hx,y,hy,-,rfl⟩ := mem_restricted.mp hz
  have h := halved (hall x hx) (x*y)
  have hq := many hm (ratio_mem (show x ∈ rows A (x*y) from
    mem_filter.mpr ⟨hx,mem_translate_iff.mpr ⟨y,hy,rfl⟩⟩))
  have := bound hsq x A
  omega

theorem sum_off (hall : ∀ x ∈ A, x*x ∈ missing A) :
    (∑ z ∈ restricted A, s A z) + A.card = A.card^2 := by
  have h : ∑ z ∈ missing A, s A z = A.card := by
    have he : ∀ z ∈ missing A, s A z = (A.filter fun a => a*a=z).card := by
      intro z hz
      unfold s
      congr 1
      ext a
      simp only [mem_filter,mem_translate_iff]
      constructor
      · rintro ⟨ha,b,hb,rfl⟩
        exact ⟨ha, congrArg (a * ·) (eq_of_missing ha hb hz)⟩
      · rintro ⟨ha,rfl⟩
        exact ⟨ha,a,ha,rfl⟩
    exact (sum_congr rfl he).trans (card_eq_sum_card_fiberwise (f := fun x => x*x)
      (s := A) (t := missing A) (fun x hx => hall x hx)).symm
  have hsum := sum_sdiff (f := s A) (restricted_subset A)
  rw [sum_s] at hsum
  rw [← hsum,← missing,h,add_comm]

theorem big_row (hsq : SquareBound G) (hall : ∀ x ∈ A, x*x ∈ missing A)
    (hm : 2*(restricted A).card+4 = 3*A.card) (hn : 4 < A.card) :
    ∃ z ∈ restricted A, 2 * s A z = A.card + 4 := by
  by_contra! he
  have h : ∑ z ∈ restricted A, 2 * s A z ≤ ∑ _z ∈ restricted A, (A.card+2) := by
    apply sum_le_sum
    intro z hz
    have h := s_cap hsq hall hm.le hz
    have hh := he z hz
    omega
  rw [← mul_sum,sum_const,smul_eq_mul] at h
  have hq := sum_off hall
  nlinarith

theorem mate (hall : ∀ x ∈ A, x*x ∈ missing A)
    (hm : 2*(restricted A).card+4 = 3*A.card) (hz : 2 * s A z = A.card + 4)
    (hx : x ∈ rows A z) : ∃ y ∈ A, y ≠ x ∧ y*y = x*x := by
  have hh := halved (hall _ (row_mem.mp hx).1) z
  have ht := many hm.le (ratio_mem hx)
  by_contra! he
  have hc : (sqrow A x).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨ha,ha'⟩ := mem_filter.mp ha
    obtain ⟨hb,hb'⟩ := mem_filter.mp hb
    exact (by_contra (fun h => he a ha h ha') : a=x).trans
      (by_contra (fun h => he b hb h hb')).symm
  omega

end Branch

end Directions
