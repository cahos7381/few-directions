module

public import Addenda.Configurations.AxisAtoms

/-!
# Short cancellations among eight unit vectors
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners
open scoped Classical

variable {O A B U X Y : Finset ℂ} {E : Finset (Finset ℂ)} {k m n : ℕ} {z : ℂ}

variable {u v w x y a b c d : ℂ} {l : ℝ} {s t : ℂ × ℂ} {h : ℕ}

open Trim LinearBound
variable {p r : ℂ}

namespace Atoms

variable {S T : Finset Mark} {i j f g : Mark} {K : ℕ}


theorem four (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hd : ‖d‖ = 1)
    (he : a+b+c+d = 0) : a+b = 0 ∨ a+c = 0 ∨ a+d = 0 := by
  have ht := congrArg (starRingEnd ℂ) he
  simp only [map_add,map_zero] at ht
  have h : (a+b)*(a+c)*(a+d) = 0 := by
    linear_combination a^2*he + a*b*c*d*ht - b*c*d*unit_conj ha -
      a*c*d*unit_conj hb - a*b*d*unit_conj hc - a*b*c*unit_conj hd
  simpa only [mul_eq_zero,or_assoc] using h

structure Regular (X : Finset ℂ) (p : ℂ) : Prop where
  size : X.card = 4
  nz : ∀ i ∈ marks X, i.1 ≠ 0
  norm : ∀ i ∈ marks X, ‖val p (productOf X) i‖ = 1
  full : ∑ i ∈ marks X, val p (productOf X) i = 0
  pair : ∀ i ∈ marks X, ∀ j ∈ marks X,
    val p (productOf X) i + val p (productOf X) j ≠ 0
  diff : ∀ i ∈ marks X, val p (productOf X) i ≠ val p (productOf X) (rev i)

theorem Regular.two (q : Regular X p) (hs : S ⊆ marks X) (hc : S.card = 2) :
    ∑ i ∈ S, val p (productOf X) i ≠ 0 := by
  obtain ⟨i,j,hi,rfl⟩ := card_eq_two.mp hc
  rw [sum_insert (by simpa using hi),sum_singleton]
  exact q.pair _ (hs (by simp)) _ (hs (by simp))

theorem Regular.three (q : Regular X p) (hs : S ⊆ marks X) (hc : S.card = 3) :
    ∑ i ∈ S, val p (productOf X) i ≠ 0 := by
  intro he
  have hr := flip_sum (fun _ hi => q.norm _ (hs hi)) (fun _ hi => q.nz _ (hs hi)) he
  have ht : S.image rev ⊆ marks X := image_subset_iff.mpr fun i hi => rev_mem (hs hi)
  by_cases h : Disjoint S (S.image rev)
  · have hw := union_subset hs ht
    have hz := sum_sdiff (f := val p (productOf X)) hw
    rw [sum_union h,he,hr,q.full,zero_add,add_zero] at hz
    apply q.two (sdiff_subset (t := S ∪ S.image rev)) _ hz
    rw [card_sdiff_of_subset hw,mark_size,q.size,card_union_of_disjoint h,
      card_image_of_injective _ rev_inj,hc]
  obtain ⟨i,hi,hj⟩ := not_disjoint_iff.mp h
  obtain ⟨j,hj',rfl⟩ := mem_image.mp hj
  have inS : ({rev j,j} : Finset Mark) ⊆ S := insert_subset hi (singleton_subset_iff.mpr hj')
  have hh : (S \ {rev j,j}).card = 1 := by rw [card_sdiff_of_subset inS,card_pair (rev_ne _),hc]
  obtain ⟨f,hf⟩ := card_eq_one.mp hh
  have hm := hs (sdiff_subset (show f ∈ S \ {rev j,j} by rw [hf];simp))
  have hl := sum_sdiff (f := val p (productOf X)) inS
  rw [hf,sum_singleton,he,sum_insert (by simpa using rev_ne j),sum_singleton] at hl
  have hl' := sum_sdiff (f := fun i => val p (productOf X) (rev i)) inS
  rw [sum_image rev_inj.injOn] at hr
  rw [hf,sum_singleton,hr,sum_insert (by simpa using rev_ne j),sum_singleton,rev_rev] at hl'
  exact q.diff f hm (by linear_combination hl - hl')


theorem Regular.short (q : Regular X p) (hs : S ⊆ marks X)
    (hp : 0 < S.card) (hn : S.card ≤ 4) :
    ∑ i ∈ S, val p (productOf X) i ≠ 0 := by
  interval_cases h : S.card
  · obtain ⟨i,rfl⟩ := card_eq_one.mp h
    rw [sum_singleton]
    exact unit_ne (q.norm i (hs (mem_singleton_self _)))
  · exact q.two hs (by omega)
  · exact q.three hs (by omega)
  obtain ⟨i,j,f,g,h₁,h₂,h₃,h₄,h₅,h₆,rfl⟩ := card_eq_four.mp h
  have hi := hs (show i ∈ ({i,j,f,g} : Finset Mark) by simp)
  have hj := hs (show j ∈ ({i,j,f,g} : Finset Mark) by simp)
  have hf := hs (show f ∈ ({i,j,f,g} : Finset Mark) by simp)
  have hg := hs (show g ∈ ({i,j,f,g} : Finset Mark) by simp)
  intro he
  simp [h₁,h₂,h₃,h₄,h₅,h₆,←add_assoc] at he
  rcases four (q.norm _ hi) (q.norm _ hj) (q.norm _ hf) (q.norm _ hg) he with h|h|h
  · exact q.pair _ hi _ hj h
  · exact q.pair _ hi _ hf h
  exact q.pair _ hi _ hg h

theorem Regular.minimal (q : Regular X p) (hs : S ⊆ marks X)
    (hp : 0 < S.card) (hn : S.card < 8) :
    ∑ i ∈ S, val p (productOf X) i ≠ 0 := by
  by_cases h : S.card ≤ 4
  · exact q.short hs hp h
  intro he
  have ht := sum_sdiff (f := val p (productOf X)) hs
  rw [he,q.full,add_zero] at ht
  have hc := card_sdiff_of_subset hs
  rw [mark_size,q.size] at hc
  exact q.short sdiff_subset (by omega) (by omega) ht

end Atoms

end Trace

end Directions
