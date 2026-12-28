module

public import Directions.Reduction.BranchDiscount

/-!
# The largest row forces many small rows via the unique involution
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


theorem single (hsq : SquareBound G) (hx : x ≠ 1) (hx' : x*x = 1)
    (hy : y ≠ 1) (hy' : y*y = 1) : x = y := by
  let B : Finset G := {1,x,y}
  have h : B.card ≤ 2 := by
    refine hsq _ 1 ?_
    intro a ha
    simp only [B,mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl|rfl <;> simp [hx',hy']
  by_contra hh
  simp [B,card_insert_of_notMem,Ne.symm hx,Ne.symm hy,hh] at h

theorem partner (hall : ∀ x ∈ A, x*x ∈ missing A)
    (hm : 2*(restricted A).card+4 = 3*A.card) (hz : 2 * s A z = A.card + 4)
    (hx : x ∈ rows A z) : ∃ d : G, d ≠ 1 ∧ d*d = 1 ∧ d*x ∈ A := by
  obtain ⟨y,hy,hne,he⟩ := mate hall hm hz hx
  refine ⟨y/x,div_ne_one.mpr hne,?_,by rwa [div_mul_cancel]⟩
  rw [div_mul_div_comm,he,div_self']

theorem common (hsq : SquareBound G) (hall : ∀ x ∈ A, x*x ∈ missing A)
    (hm : 2*(restricted A).card+4 = 3*A.card) (hz : 2 * s A z = A.card + 4) :
    ∃ d : G, d ≠ 1 ∧ (∀ x ∈ rows A z, d*x ∈ A) ∧ s A z ≤ r A d := by
  have hc : (rows A z).card = s A z := rfl
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (rows A z).card by omega)
  obtain ⟨d,hd,hd',-⟩ := partner hall hm hz hx
  have h (y) (hy : y ∈ rows A z) : d*y ∈ A := by
    obtain ⟨e,he,he',h⟩ := partner hall hm hz hy
    rwa [single hsq hd hd' he he']
  refine ⟨d,hd,h,?_⟩
  rw [← hc,← r_inv]
  apply card_le_card
  intro y hy
  exact mem_inter.mpr ⟨(row_mem.mp hy).1,mem_translate_inv.mpr (by rw [inv_inv];exact h y hy)⟩

theorem discounted (hsq : SquareBound G) (hall : ∀ x ∈ A, x*x ∈ missing A)
    (hm : 2*(restricted A).card+4 = 3*A.card) (hz : 2 * s A z = A.card + 4) :
    ∃ B ⊆ restricted A, s A z ≤ 2 * B.card ∧ ∀ b ∈ B, 2 * s A b ≤ A.card := by
  obtain ⟨d,hd,h,hq⟩ := common hsq hall hm hz
  let f (x : G) := d * (x*x)
  let B := (rows A z).image f
  have hb (x) (hx : x ∈ rows A z) : x ∈ A := (row_mem.mp hx).1
  refine ⟨B,?_,?_,?_⟩
  · intro b hb'
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hb'
    unfold f
    rw [← mul_assoc]
    exact mul_mem_restricted (h x hx) (hb _ hx)
      (fun he => hd (mul_right_cancel (he.trans (one_mul x).symm)))
  · apply card_le_mul_card_image_of_maps_to (f := f) (s := rows A z)
      (fun _ hx => mem_image_of_mem f hx)
    intro b _
    refine hsq _ (d⁻¹*b) ?_
    intro x hx
    rw [← (mem_filter.mp hx).2]
    exact (inv_mul_cancel_left d (x*x)).symm
  · intro b hb'
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hb'
    have hv := halved (hall x (hb _ hx)) (f x)
    rw [show f x / (x*x) = d by unfold f;rw [mul_div_cancel_right]] at hv
    have := bound hsq x A
    omega

theorem no_gap (hsq : SquareBound G) (hall : ∀ x ∈ A, x*x ∈ missing A)
    (hm : 2*(restricted A).card+4 = 3*A.card) (hn : 4 < A.card) : False := by
  obtain ⟨z,-,hz⟩ := big_row hsq hall hm hn
  obtain ⟨B,hb,hlo,hhi⟩ := discounted hsq hall hm hz
  have h : ∑ b ∈ B, 2 * s A b ≤ ∑ _b ∈ B, A.card := sum_le_sum hhi
  have ht : ∑ b ∈ (restricted A \ B), 2 * s A b ≤
      ∑ _b ∈ (restricted A \ B), (A.card + 4) :=
    sum_le_sum fun b h => s_cap hsq hall hm.le (mem_sdiff.mp h).1
  rw [← mul_sum,sum_const,smul_eq_mul] at h ht
  have hd := add_le_add ht h
  rw [← mul_add,sum_sdiff hb] at hd
  have hc := card_sdiff_add_card_eq_card hb
  have hq := sum_off hall
  have he : A.card ≤ 6 := by
    by_contra! hu
    nlinarith
  have h6 : A.card = 6 := by omega
  rw [h6] at hd hq
  norm_num at hd hq
  omega

theorem strict_product (hsq : SquareBound G) (h1 : 1 ∈ A) (hn : 4 < A.card)
    (hm : 2*(restricted A).card+4 ≤ 3*A.card) :
    IsFiniteSubgroup (A/A) ∧ A ⊆ A/A ∧ (A/A).card + 2 < 2*A.card ∧ restricted A = A/A := by
  have hs : A ⊆ A/A := fun x hx => by simpa using div_mem_div hx h1
  have hh : IsFiniteSubgroup (A/A) ∧ (A/A).card+2 < 2*A.card := by
    by_cases ht : 2*(restricted A).card+5 ≤ 3*A.card
    · exact margin h1 hn.le ht
    by_cases he : ∃ y ∈ A, y*y ∈ restricted A
    · obtain ⟨y,hy,hy'⟩ := he
      exact represented h1 hn.le hm hy hy'
    push Not at he
    exact (no_gap hsq (fun x hx => mem_sdiff.mpr ⟨mul_mem_mul hx hx,he x hx⟩)
      (by omega) hn).elim
  exact ⟨hh.1,hs,hh.2,dense_one hsq hh.1 hs hh.2⟩

end Branch

end Directions
