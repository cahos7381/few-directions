module

public import Directions.Occupancy.QuarterPairs

/-!
# The only three- or four-phase possibilities

If S has three or four distinct non-antipodal phases and SS contains all
negative squares, then |SS| < 2|S| requires four phases and seven products.
Up to rotation the phases are 1, i, x, ix where x² = ±i.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open scoped Pointwise

namespace Phase

variable {S : Finset ℂ} {x : ℂ}

def quartet (x : ℂ) : Finset ℂ := {1, I, x, I*x}

def seven (x : ℂ) : Finset ℂ := {x^2, -(x^2), I*x, x, -x, 1, -1}

structure Apart (x : ℂ) : Prop where
  nz : x ≠ 0
  one : x ≠ 1
  neg_one : x ≠ -1
  im : x ≠ I
  neg_im : x ≠ -I

theorem im_one : I ≠ 1 := by
  intro he
  have := I_sq
  rw [he] at this
  norm_num at this

theorem im_neg_one : I ≠ -1 := by
  intro he
  have := I_sq
  rw [he] at this
  norm_num at this

theorem apart (ha : AntipodeFree S) (h1 : 1 ∈ S) (hi : I ∈ S)
    (hx : x ∈ S) (hix : I*x ∈ S) (hne : x ≠ 1) : Apart x :=
  ⟨ne_zero ha hx, hne, fun he => ha _ h1 (he ▸ hx),
    fun he => ha _ h1 (by rwa [he, I_mul_I] at hix), fun he => ha _ hi (he ▸ hx)⟩

namespace Apart

theorem im_one' (h : Apart x) : I*x ≠ 1 := by
  intro he
  apply h.neg_im
  apply mul_left_cancel₀ I_ne_zero
  rw [he, mul_neg, I_mul_I, neg_neg]

theorem im_neg_one' (h : Apart x) : I*x ≠ -1 := by
  intro he
  exact h.im (mul_left_cancel₀ I_ne_zero (he.trans I_mul_I.symm))

theorem im_im (h : Apart x) : I*x ≠ I := fun he =>
  h.one (mul_left_cancel₀ I_ne_zero (he.trans (mul_one I).symm))

theorem im_self (h : Apart x) : I*x ≠ x := fun he =>
  im_one (mul_right_cancel₀ h.nz (he.trans (one_mul x).symm))

theorem im_neg_self (h : Apart x) : I*x ≠ -x := fun he =>
  im_neg_one (mul_right_cancel₀ h.nz (he.trans (neg_one_mul x).symm))

theorem sq_one (h : Apart x) : x^2 ≠ 1 :=
  fun he => (sq_eq_one_iff.mp he).elim h.one h.neg_one

theorem sq_neg_one (h : Apart x) : x^2 ≠ -1 :=
  fun he => (sq_eq_sq_iff_eq_or_eq_neg.mp (he.trans I_sq.symm)).elim h.im h.neg_im

theorem sq_diff (h : Apart x) (c : ℂ) (hc : x ≠ c) : x^2 ≠ c*x := by
  rw [pow_two]
  exact (mul_left_injective₀ h.nz).ne hc

theorem card_four (h : Apart x) : (quartet x).card = 4 := by
  have h1 : (1 : ℂ) ∉ ({I, x, I*x} : Finset ℂ) := by
    simp [Ne.symm im_one, Ne.symm h.one, Ne.symm h.im_one']
  have h2 : I ∉ ({x, I*x} : Finset ℂ) := by simp [Ne.symm h.im, Ne.symm h.im_im]
  have h3 : x ∉ ({I*x} : Finset ℂ) := by simp [Ne.symm h.im_self]
  rw [quartet, card_insert_of_notMem h1, card_insert_of_notMem h2, card_insert_of_notMem h3,
    card_singleton]

theorem card_seven (h : Apart x) : (seven x).card = 7 := by
  have hn : x ≠ -x := fun he => h.nz (neg_eq_self.mp he.symm)
  have hn' : x^2 ≠ -(x^2) := fun he => pow_ne_zero 2 h.nz (neg_eq_self.mp he.symm)
  have h₁ : x^2 ≠ x := by simpa using h.sq_diff 1 h.one
  have h₂ : x^2 ≠ -x := by simpa using h.sq_diff (-1) h.neg_one
  have h₃ := h.sq_diff I h.im
  have h₄ : x^2 ≠ -(I*x) := by simpa using h.sq_diff (-I) h.neg_im
  have ha : x^2 ∉ ({-(x^2), I*x, x, -x, 1, -1} : Finset ℂ) := by
    simp [hn', h₁, h₂, h₃, h.sq_one, h.sq_neg_one]
  have hb : -(x^2) ∉ ({I*x, x, -x, 1, -1} : Finset ℂ) := by
    simp [neg_eq_iff_eq_neg, h₁, h₂, h₄, h.sq_one, h.sq_neg_one]
  have hc : I*x ∉ ({x, -x, 1, -1} : Finset ℂ) := by
    simp [h.im_self, h.im_neg_self, h.im_one', h.im_neg_one']
  have hd : x ∉ ({-x, 1, -1} : Finset ℂ) := by simp [hn, h.one, h.neg_one]
  have he : -x ∉ ({1, -1} : Finset ℂ) := by simp [neg_eq_iff_eq_neg, h.one, h.neg_one]
  rw [seven, card_insert_of_notMem ha, card_insert_of_notMem hb, card_insert_of_notMem hc,
    card_insert_of_notMem hd, card_insert_of_notMem he, card_insert_of_notMem (by norm_num),
    card_singleton]

theorem im_mem_seven (h : Apart x) (hi : I ∈ seven x) : x^2 = I ∨ x^2 = -I := by
  have hn : I ≠ -x := fun he => h.neg_im (by rw [he, neg_neg])
  simp only [seven, mem_insert, mem_singleton, Ne.symm h.im_im, Ne.symm h.im, hn,
    im_one, im_neg_one, or_false] at hi
  exact hi.imp Eq.symm (fun he => by rw [he, neg_neg])

end Apart

theorem seven_sub (hc : Covered S) (h1 : 1 ∈ S) (hi : I ∈ S)
    (hx : x ∈ S) (hix : I*x ∈ S) : seven x ⊆ S*S := by
  have hn : -x ∈ S*S := by
    have hh := mul_mem_mul hi hix
    rwa [← mul_assoc, I_mul_I, neg_one_mul] at hh
  have h := subset_mul_right S h1
  simp only [seven, insert_subset_iff, singleton_subset_iff]
  exact ⟨by rw [pow_two]; exact mul_mem_mul hx hx, hc x hx, h hix, h hx, hn,
    h h1, by simpa using hc 1 h1⟩

theorem normalized (ha : AntipodeFree S) (hc : Covered S) (h1 : 1 ∈ S) (hi : I ∈ S)
    (hl : 3 ≤ S.card) (hu : S.card ≤ 4) (hs : (S*S).card < 2*S.card) :
    S.card = 4 ∧ (S*S).card = 7 ∧ ∃ x : ℂ, (x^2 = I ∨ x^2 = -I) ∧ S = quartet x := by
  obtain ⟨x, hx, hix, hn⟩ := second ha hc h1 hi hl hs
  have hm := apart ha h1 hi hx hix hn
  have hsub : quartet x ⊆ S := by
    simp only [quartet, insert_subset_iff, singleton_subset_iff]
    exact ⟨h1, hi, hx, hix⟩
  have hsub' := seven_sub hc h1 hi hx hix
  have h7 := hm.card_seven
  have h4 := hm.card_four
  have hle := card_le_card hsub'
  have he : S = quartet x := (eq_of_subset_of_card_le hsub (by omega)).symm
  have he' : seven x = S*S := eq_of_subset_of_card_le hsub' (by omega)
  have hi' : I ∈ seven x := he'.symm ▸ subset_mul_right S h1 hi
  exact ⟨by omega, by omega, x, hm.im_mem_seven hi', he⟩

theorem three_or_four (ha : AntipodeFree S) (hc : Covered S)
    (hl : 3 ≤ S.card) (hu : S.card ≤ 4) (hs : (S*S).card < 2*S.card) :
    S.card = 4 ∧ (S*S).card = 7 ∧ ∃ u ∈ S, ∃ x : ℂ,
      (x^2 = I ∨ x^2 = -I) ∧ scale u⁻¹ S = quartet x := by
  obtain ⟨u, hu', hi⟩ := first ha hc hs
  have hm := ne_zero ha hu'
  have hn := inv_ne_zero hm
  have hh := scale_card hn S
  have hp : (scale u⁻¹ S * scale u⁻¹ S).card = (S*S).card := by
    rw [scale_mul, scale_card (pow_ne_zero 2 hn)]
  have h1 : 1 ∈ scale u⁻¹ S := mem_image.mpr ⟨u, hu', inv_mul_cancel₀ hm⟩
  have hi' : I ∈ scale u⁻¹ S := mem_image.mpr ⟨I*u, hi, by
    rw [mul_comm I u, inv_mul_cancel_left₀ hm]⟩
  obtain ⟨he, hf, hx⟩ := normalized (scale_free ha hn) (scale_covered hc _) h1 hi'
    (by omega) (by omega) (by omega)
  exact ⟨by omega, by omega, u, hu', hx⟩

end Phase

end Directions
