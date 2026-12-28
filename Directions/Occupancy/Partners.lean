module

public import Directions.Occupancy.Reduction

/-!
# Every phase has a quarter-turn partner

A negative square in the diagonal gives an element j with j² = e.
Since the quotient phases form a transversal, every translated pair
{jx, ejx} meets the set. This also forces even quotient size / 2.
-/

@[expose] public section

noncomputable section
open Finset
open scoped Pointwise

namespace Directions

namespace Signed

variable {G : Type*} [CommGroup G] [DecidableEq G]
variable {A B U H : Finset G} {f : G →* G} {e u v : G}

structure Transversal (e : G) (U A : Finset G) : Prop where
  group : IsFiniteSubgroup U
  sign : Sign e
  mem : e ∈ U
  sub : A ⊆ U
  free : Free e A
  size : U.card = 2*A.card
  card : (A*A).card + 1 = 2*A.card
  covered : ∀ x ∈ A, e*(x*x) ∈ A*A

theorem Hyper.reduced (hh : Hyper (ambient e A) A H) (h : Small e A) (hf : QuotientBy H f) :
    Transversal e ((ambient e A).image f) (A.image f) :=
  ⟨QuotientBy.image_group _ h.group, h.sign, mem_image.mpr ⟨e,h.mem,hh.clear h hf⟩,
    image_mono _ h.sub, hh.free h hf, hh.transversal h hf, hh.product_card h hf,
    hh.covered h hf⟩

omit [DecidableEq G] in
theorem Sign.mul_self (h : Sign e) (u : G) : (e*u)*(e*u) = u*u := by
  rw [mul_mul_mul_comm, h.sq, one_mul]

omit [DecidableEq G] in
theorem Sign.left (h : Sign e) (u : G) : e*(e*u) = u := by rw [← mul_assoc, h.sq, one_mul]

omit [DecidableEq G] in
theorem Sign.even (he : Sign e) (hu : IsFiniteSubgroup U) (hx : e ∈ U) : Even U.card := by
  apply Nat.not_odd_iff_even.mp
  rintro ⟨k,hk⟩
  have h := TwoAtom.power_card hu hx
  rw [hk, pow_succ, pow_mul, pow_two, he.sq, one_pow, one_mul] at h
  exact he.ne h

theorem Transversal.choice (h : Transversal e U A) {x : G} (hx : x ∈ U) :
    x ∈ A ∨ e*x ∈ A := by
  have hs : A ∪ translate e A ⊆ U :=
    union_subset h.sub ((translate_subset_mul h.mem).trans
      (TwoAtom.prod_sub h.group (Subset.refl _) h.sub))
  have he := eq_of_subset_of_card_le hs (by
    rw [card_union_of_disjoint h.free.disjoint, card_translate, h.size, two_mul])
  rcases mem_union.mp (he.symm.subset hx) with h₁ | h₁
  · exact Or.inl h₁
  obtain ⟨y,hy,rfl⟩ := mem_translate_iff.mp h₁
  exact Or.inr (by rwa [h.sign.left])

theorem Transversal.quarter (h : Transversal e U A) : ∃ j ∈ U, j*j = e := by
  have hn : ¬ Disjoint (diagonal A) (translate e (diagonal A)) := by
    intro hd
    have hs : translate e (diagonal A) ⊆ A*A := by
      intro z hz
      obtain ⟨w,hw,rfl⟩ := mem_translate_iff.mp hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
      exact h.covered x hx
    have hc := card_le_card (union_subset (diagonal_sub _) hs)
    rw [card_union_of_disjoint hd, card_translate, h.free.diagonal_card h.sign] at hc
    have := h.card
    omega
  obtain ⟨z,hz,hz'⟩ := not_disjoint_iff.mp hn
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  obtain ⟨w,hw,he⟩ := mem_translate_iff.mp hz'
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hw
  exact ⟨x/y,h.group.div_mem (h.sub hx) (h.sub hy), by
    rw [div_mul_div_comm, ← he, mul_div_cancel_right]⟩

theorem Transversal.even (h : Transversal e U A) : Even A.card := by
  obtain ⟨j,hj,hq⟩ := h.quarter
  apply Nat.not_odd_iff_even.mp
  rintro ⟨k,hk⟩
  have he := TwoAtom.power_card h.group hj
  rw [h.size, pow_mul, pow_two, hq, hk, pow_succ, pow_mul, pow_two, h.sign.sq,
    one_pow, one_mul] at he
  exact h.sign.ne he

theorem Transversal.partner (h : Transversal e U A) (hu : u ∈ A) :
    ∃ v ∈ A, v ≠ u ∧ e*(v*v) = u*u := by
  obtain ⟨j,hj,hq⟩ := h.quarter
  have he : e*((j*u)*(j*u)) = u*u := by rw [mul_mul_mul_comm j, hq, h.sign.left]
  have hn (v : G) (he : e*(v*v) = u*u) : v ≠ u := by
    rintro rfl
    exact h.sign.ne (mul_right_cancel (he.trans (one_mul _).symm))
  rcases h.choice (h.group.mul_mem hj (h.sub hu)) with hv | hv
  · exact ⟨_,hv,hn _ he,he⟩
  have he' : e*((e*(j*u))*(e*(j*u))) = u*u := by rw [h.sign.mul_self, he]
  exact ⟨_,hv,hn _ he',he'⟩

end Signed

end Directions
