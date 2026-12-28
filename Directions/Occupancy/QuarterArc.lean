module

public import Directions.Occupancy.Saturated

/-!
# Excluding perpendicular contacts

At distance √2, every orbit of quarter turns contains a root at or
behind the two contacts. With only one interior point and few missing
roots, this is impossible in a large polygon.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Chord

open scoped Pointwise

variable {P A : Finset ℂ} {p t u z x : ℂ} {n : ℕ}

theorem orthogonal_roots (hn : 0 < n) (ht : t ∈ roots n) (hu : u ∈ roots n)
    (hr : t^2+u^2 = 0) : Even n ∧ I ∈ roots n := by
  have h1 : t/u ∈ roots n := by rw [div_eq_mul_inv]; exact mul_mem_roots hn ht (inv_mem_roots hn hu)
  have hh : (t/u)^2 = -1 := by
    rw [div_pow,div_eq_iff (pow_ne_zero 2 (unit_ne (roots_unit hn hu)))]
    linear_combination hr
  have hneg : (-1 : ℂ) ∈ roots n := hh ▸ (show (t/u)^2 ∈ roots n by
    rw [pow_two]; exact mul_mem_roots hn h1 h1)
  have he : Even n := by
    by_contra h
    rw [mem_roots hn,(Nat.not_even_iff_odd.mp h).neg_one_pow] at hneg
    norm_num at hneg
  refine ⟨he,?_⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hh.trans I_sq.symm) with e|e
  · rwa [e] at h1
  rw [e,mem_roots hn,he.neg_pow,← mem_roots hn] at h1
  exact h1

theorem rotate_cover (hn : 0 < n) (he : Even n) (hi : I ∈ roots n)
    (hr : p*conj p = 2) :
    n ≤ 4*((roots n).filter fun t => 1 ≤ (t*conj p).re).card := by
  let T := (roots n).filter fun t => 1 ≤ (t*conj p).re
  let R : Finset ℂ := {1,-1,I,-I}
  have hr' : ‖p‖^2 = 2 := by
    rw [Complex.mul_conj',← ofReal_pow] at hr
    exact_mod_cast hr
  have neg (z : ℂ) (hz : z ∈ roots n) : -z ∈ roots n := by
    rwa [mem_roots hn,he.neg_pow,← mem_roots hn]
  have hs : roots n ⊆ R*T := by
    intro x hx
    have hat : I*x ∈ roots n := mul_mem_roots hn hi hx
    have hor (y : ℂ) (hy : y ∈ roots n) (a : ℂ) (ha : a ∈ R) (hab : -a ∈ R)
        (h : a*y=x) (hl : 1 ≤ |(y*conj p).re|) : x ∈ R*T := by
      rcases le_abs.mp hl with h₁|h₁
      · exact mem_mul.mpr ⟨a,ha,_,mem_filter.mpr ⟨hy,h₁⟩,h⟩
      exact mem_mul.mpr ⟨-a,hab,-y,mem_filter.mpr ⟨neg y hy,
        by rw [neg_mul,neg_re]; linarith⟩,by rw [neg_mul_neg,h]⟩
    have hc := projected_sq (roots_unit hn hx) p
    rw [hr'] at hc
    by_cases ha : 1 ≤ |(x*conj p).re|
    · exact hor x hx 1 (by simp [R]) (by simp [R]) (one_mul x) ha
    refine hor _ hat (-I) (by simp [R]) (by simp [R]) (by rw [← mul_assoc,neg_mul,I_mul_I]; simp) ?_
    rw [mul_assoc,I_mul_re,abs_neg]
    by_contra! hb
    have h₁ := abs_lt.mp (lt_of_not_ge ha)
    have h₂ := abs_lt.mp hb
    nlinarith [mul_pos (sub_pos.mpr h₁.2) (show 0 < (x*conj p).re+1 by linarith),
      mul_pos (sub_pos.mpr h₂.2) (show 0 < (x*conj p).im+1 by linarith)]
  have hb : R.card ≤ 4 := (card_insert_le ..).trans (Nat.succ_le_succ
    ((card_insert_le ..).trans (Nat.succ_le_succ card_le_two)))
  have hc := (card_le_card hs).trans (card_mul_le.trans (Nat.mul_le_mul_right _ hb))
  rwa [card_roots hn] at hc

theorem Touch.unique (ht : Touch p t) (hu : Touch p u) (hn : t ≠ u)
    (hx : Touch p x) : x = t ∨ x = u := by
  by_contra! he
  have h₁ := ht.polar hx he.1.symm
  have h₂ := hu.polar hx he.2.symm
  have h0 : conj p ≠ 0 := by
    intro h
    rw [h,mul_zero] at h₁
    norm_num at h₁
  exact hn (add_right_cancel (mul_right_cancel₀ h0 (h₁.trans h₂.symm)))

theorem quarter_small (hp : p ∈ P) (hi : SingleInterior P z) (hm : (roots n \ P).card ≤ 7)
    (hn : 0 < n) (ho : ‖p‖ ≠ 1) (ht : t ∈ roots n) (hu : u ∈ roots n)
    (hta : t ∈ P) (hua : u ∈ P) (hne : t ≠ u)
    (ht' : Touch p t) (hu' : Touch p u) (hr : t^2+u^2 = 0) : n ≤ 40 := by
  obtain ⟨he,hI⟩ := orthogonal_roots hn ht hu hr
  have hc := rotate_cover hn he hI (ht'.square_radius hu' hne hr)
  have hs : (roots n).filter (fun t => 1 ≤ (t*conj p).re) ⊆ (roots n \ P) ∪ {t,u,z} := by
    intro x hx
    obtain ⟨hx,hd⟩ := mem_filter.mp hx
    by_cases hx' : x ∈ P
    · apply mem_union_right
      rcases hd.eq_or_lt with h|h
      · rcases ht'.unique hu' hne ((contact (roots_unit hn hx)).mpr h.symm) with rfl|rfl <;> simp
      have he' : x = z := by
        by_contra he'
        exact behind ht' hu' hne (roots_unit hn ht) (roots_unit hn hu) (roots_unit hn hx)
          ho h hp hta hua (hi.vertex hx' he')
      simp [he']
    exact mem_union_left _ (mem_sdiff.mpr ⟨hx,hx'⟩)
  have ht3 : ({t,u,z} : Finset ℂ).card ≤ 3 :=
    (card_insert_le ..).trans (Nat.succ_le_succ card_le_two)
  have := (card_le_card hs).trans (card_union_le ..)
  omega


theorem two_sides {x y : ℂ} (hm : (A \ P).card ≤ 1)
    (hx : x ∈ A) (hy : y ∈ A) (hx' : -x ∈ A) (hy' : -y ∈ A)
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hn : x ≠ -y) :
    (x ∈ P ∧ y ∈ P) ∨ (-x ∈ P ∧ -y ∈ P) := by
  have miss (a b : ℂ) (ha : a ∈ A) (hb : b ∈ A) (hne : a ≠ b) (h : a ∉ P) : b ∈ P :=
    by_contra fun h' => hne (card_le_one.mp hm a (mem_sdiff.mpr ⟨ha,h⟩) b (mem_sdiff.mpr ⟨hb,h'⟩))
  by_cases h : x ∈ P
  · by_cases h' : y ∈ P
    · exact Or.inl ⟨h,h'⟩
    exact Or.inr ⟨miss y _ hy hx' (fun e => hn (by rw [e,neg_neg])) h',
      miss y _ hy hy' (fun e => hy0 (neg_eq_self.mp e.symm)) h'⟩
  exact Or.inr ⟨miss x _ hx hx' (fun e => hx0 (neg_eq_self.mp e.symm)) h,
    miss x _ hx hy' hn h⟩

theorem Saturated.sparse (h : Saturated A p n) (hp : p ∈ P) (hi : SingleInterior P z)
    (ha : A ⊆ P ∨ -p ∈ P) (hg : (A \ P).card ≤ 1) (hl : 40 < n)
    (ht : t ∈ A) (hu : u ∈ A) (hn : t ≠ u) (ht' : Touch p t) (hu' : Touch p u) :
    t^2+u^2 ≠ 0 := by
  intro hr
  have hm : (roots n \ P).card ≤ 7 := by
    have hs : roots n \ P ⊆ (roots n \ A) ∪ (A \ P) := by
      intro x hx
      obtain ⟨hx,h⟩ := mem_sdiff.mp hx
      by_cases he : x ∈ A
      · exact mem_union_right _ (mem_sdiff.mpr ⟨he,h⟩)
      exact mem_union_left _ (mem_sdiff.mpr ⟨hx,he⟩)
    exact ((card_le_card hs).trans (card_union_le ..)).trans (Nat.add_le_add h.holes hg)
  have he := (orthogonal_roots h.pos (h.sub ht) (h.sub hu) hr).1
  have ht₁ := h.neg_contact ht hu hn ht' hu' he
  have hu₁ := h.neg_contact hu ht hn.symm hu' ht' he
  apply hl.not_ge
  by_cases htu : t ∈ P ∧ u ∈ P
  · exact quarter_small hp hi hm h.pos h.off (h.sub ht) (h.sub hu)
      htu.1 htu.2 hn ht' hu' hr
  have hp' := ha.resolve_left (fun h => htu ⟨h ht,h hu⟩)
  have hh := (two_sides hg ht hu ht₁ hu₁ (unit_ne (roots_unit h.pos (h.sub ht)))
    (unit_ne (roots_unit h.pos (h.sub hu))) (ht'.not_opposite hu' hn)).resolve_left htu
  exact quarter_small hp' hi hm h.pos (by rw [norm_neg]; exact h.off)
    (h.sub ht₁) (h.sub hu₁) hh.1 hh.2 (neg_injective.ne hn) ht'.neg hu'.neg
    (by rwa [neg_sq,neg_sq])

theorem Saturated.even_full (h : Saturated A p n) (hp : p ∈ P) (hi : SingleInterior P z)
    (ha : A ⊆ P ∨ -p ∈ P) (hg : (A \ P).card ≤ 1) (hl : 40 < n) (he : Even A.card) :
    A = roots n := by
  obtain ⟨t,ht,u,hu,hn,ht',hu'⟩ := h.contacts
  have hr := h.sparse hp hi ha hg hl ht hu hn ht' hu'
  have hc := h.one_hole ht hu hn ht' hu' hr
  by_contra hne
  obtain ⟨x,hx,hx'⟩ := not_subset.mp (fun hh => hne (Subset.antisymm h.sub hh))
  have hy := h.sub (h.only_axis ht hu hn ht' hu' hr hx hx').1
  have he' : Even n := by
    by_contra hodd
    rw [mem_roots h.pos,(Nat.not_even_iff_odd.mp hodd).neg_pow,
      (mem_roots h.pos).mp hx] at hy
    norm_num at hy
  have hh := card_sdiff_add_card_eq_card h.sub
  rw [card_roots h.pos] at hh
  have hpos := card_pos.mpr (show (roots n \ A).Nonempty from ⟨x,mem_sdiff.mpr ⟨hx,hx'⟩⟩)
  rw [Nat.even_iff] at he he'
  omega

end Chord

end Directions
