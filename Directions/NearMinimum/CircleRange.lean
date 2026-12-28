module

public import Directions.Occupancy.Fresh

/-!
# All chord counts from a to a choose two on a circle

An initial segment of a regular polygon covers the lower half of the
inductive step. Adding a fresh point on the circle covers the rest.
A fresh interior point then produces the entire upper interval for
one interior point.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

variable {a k n m : ℕ} {g : ℂ}

theorem Phase.short_arc (hg : IsPrimitiveRoot g k) (ha : 3 ≤ a)
    (hl : a ≤ k) (hu : k ≤ 2*a-3) :
    (arc g a).card = a ∧ UnitSet (arc g a) ∧ (lines (arc g a)).card = k := by
  have hk : 0 < k := by omega
  have hc : (arc g a).card = a := by
    rw [arc,card_image_of_injOn,card_range]
    intro i hi j hj
    exact hg.pow_inj ((mem_range.mp hi).trans_le hl) ((mem_range.mp hj).trans_le hl)
  have hs : strip g a = (roots k).image (-·) := by
    ext z
    rw [mem_strip]
    constructor
    · rintro ⟨i,_,_,rfl⟩
      apply mem_image_of_mem
      rw [mem_roots hk,← pow_mul,mul_comm,pow_mul,hg.pow_eq_one,one_pow]
    intro hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    have : NeZero k := ⟨hk.ne'⟩
    obtain ⟨i,hi,rfl⟩ := hg.eq_pow_of_pow_eq_one ((mem_roots hk).mp hx)
    rcases Nat.eq_zero_or_pos i with rfl|h
    · exact ⟨k,hk,hu,by rw [pow_zero,hg.pow_eq_one]⟩
    exact ⟨i,h,by omega,rfl⟩
  refine ⟨hc,arc_unit_of_order hg hk,?_⟩
  rw [card_lines,arc_codes_of_order hg ha hl,hs,card_image_of_injective _ neg_injective,
    card_roots hk]

/-- A circle suffices to realize every count from a through C(a,2). -/
theorem circle_range (ha : 3 ≤ a) (hl : a ≤ k) (hu : k ≤ a.choose 2) :
    ∃ A : Finset ℂ, A.card = a ∧ Phase.UnitSet A ∧ (lines A).card = k := by
  induction a generalizing k with
  | zero => omega
  | succ b ih =>
    by_cases h : k ≤ 2*(b+1)-3
    · exact ⟨_,Phase.short_arc (isPrimitiveRoot_exp _ (by omega)) ha hl h⟩
    rw [Nat.choose_succ_succ,Nat.choose_one_right] at hu
    change k ≤ b + b.choose 2 at hu
    have hb : 3 ≤ b := by
      by_contra! h'
      rw [show b = 2 by omega] at hu
      norm_num at hu
      omega
    obtain ⟨A,hA,hU,hk⟩ := ih (k := k-b) hb (by omega) (by omega)
    obtain ⟨p,hp,hf⟩ := fresh_circle A
    refine ⟨insert p A,by rw [card_insert_of_notMem hf.1,hA],?_,by rw [hf.count,hA,hk]; omega⟩
    intro x hx
    rcases mem_insert.mp hx with rfl|hx
    · exact hp
    exact hU x hx

theorem high_range (hn : 4 ≤ n) (hl : 2*n ≤ m+2) (hu : m ≤ n.choose 2) :
    m ∈ spectrum n := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  rw [Nat.choose_succ_succ,Nat.choose_one_right] at hu
  change m ≤ a + a.choose 2 at hu
  obtain ⟨A,hA,hU,hk⟩ := circle_range (a := a) (k := m-a) (by omega) (by omega) (by omega)
  have ht := hU.interior_add (by omega)
  rw [hA,hk,Nat.sub_add_cancel (by omega)] at ht
  exact ht

end Directions
