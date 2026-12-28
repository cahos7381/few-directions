module

public import Directions.Margin.Mantle27TorusFortyEight

/-!
# A prime above two in the ring of algebraic integers with odd denominators
-/

@[expose] public section
noncomputable section
open Finset Polynomial
open scoped Classical

namespace Directions.Biquad
open Directions.Torsion

namespace Dyadic

/-- The inverse image in the ambient field of a prime of O above 2. -/
structure Place where
  small : ℂ → Prop
  zero : small 0
  two : small 2
  one : ¬ small 1
  add : ∀ {x y}, small x → small y → small (x+y)
  mul : ∀ {x y}, x ∈ O → small y → small (x*y)
  prime : ∀ {x y}, x ∈ O → y ∈ O → small (x*y) → small x ∨ small y

namespace Place

theorem exists_place : Nonempty Place := by
  let two : O := ⟨2,by simp⟩
  have hi : Ideal.span ({two} : Set O) ≠ ⊤ := by
    intro h
    obtain ⟨b,hb⟩ := isUnit_iff_exists_inv.mp (Ideal.span_singleton_eq_top.mp h)
    have he : 2*(b:ℂ) = 1 := congrArg Subtype.val hb
    apply half_not_mem
    rw [← eq_inv_of_mul_eq_one_right he]
    exact b.property
  obtain ⟨M,hM,hsub⟩ := Ideal.exists_le_maximal _ hi
  let small (x : ℂ) := ∃ h : x ∈ O, (⟨x,h⟩ : O) ∈ M
  refine ⟨⟨small,⟨O.zero_mem,M.zero_mem⟩,?_,?_,?_,?_,?_⟩⟩
  · have hM2 : two ∈ M := hsub (Ideal.subset_span (Set.mem_singleton _))
    exact ⟨two.property,hM2⟩
  · rintro ⟨h,h'⟩
    exact (Ideal.ne_top_iff_one M).mp hM.ne_top h'
  · rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩
    exact ⟨O.add_mem hx hy,M.add_mem hx' hy'⟩
  · rintro x y hx ⟨hy,hy'⟩
    exact ⟨O.mul_mem hx hy,M.mul_mem_left ⟨x,hx⟩ hy'⟩
  rintro x y hx hy ⟨_,hxy⟩
  rcases hM.isPrime.mem_or_mem (x:=⟨x,hx⟩) (y:=⟨y,hy⟩) hxy with h|h
  · exact .inl ⟨hx,h⟩
  exact .inr ⟨hy,h⟩

variable (M : Place) {x y : ℂ}

theorem neg (h : M.small x) : M.small (-x) := by
  simpa only [neg_one_mul] using M.mul (O.neg_mem O.one_mem) h

theorem sub (h : M.small x) (g : M.small y) : M.small (x-y) := by
  rw [sub_eq_add_neg]
  exact M.add h (M.neg g)

theorem outside_mul (hx : x ∈ O) (hy : y ∈ O) (h : ¬ M.small x) (g : ¬ M.small y) :
    ¬ M.small (x*y) := fun hm => (M.prime hx hy hm).elim h g

theorem outside_ne (h : ¬ M.small x) : x ≠ 0 := by
  intro he
  exact h (he.symm ▸ M.zero)

end Place
end Dyadic

end Directions.Biquad
