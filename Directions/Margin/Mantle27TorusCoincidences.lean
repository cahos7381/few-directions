module

public import Directions.Margin.Mantle27TorusMultiplicity

/-!
# Prices for the exceptional signs in a row
-/

@[expose] public section
noncomputable section
open Finset Polynomial
open scoped Classical

namespace Directions.Biquad
open Directions.Torsion

namespace Dyadic.Quad

variable {Q : Quad} {S : Finset (ℂ × ℂ)} {h : ℕ} {x y z t u v g : ℂ}

namespace Row

variable (r : Q.Row S h u v)

include r

theorem small_both (hu : u^(4*h) ≠ 1) (hn : ¬Q.Aligned h v) : (Q.bothSet S).card ≤ 2 := by
  rcases (Q.bothSet S).eq_empty_or_nonempty with he|⟨q,hq⟩
  · simp [he]
  have hi := r.x_inj hn
  have hj : Set.InjOn Prod.fst (Q.bothSet S : Set (ℂ × ℂ)) :=
    fun _ hp _ hq => hi (mem_filter.mp hp).1 (mem_filter.mp hq).1
  rw [← card_image_of_injOn hj]
  have hs : (Q.bothSet S).image Prod.fst ⊆ {q.1,-q.1} := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    simp only [mem_insert,mem_singleton]
    exact sq_eq_sq_iff_eq_or_eq_neg.mp ((r.both_square p hp q hq).resolve_right
      (r.no_inverse hu p (mem_filter.mp hp).1 q (mem_filter.mp hq).1))
  exact (card_le_card hs).trans (card_le_two ..)

theorem axis_cases (p) (hp : p ∈ Q.axisSet S) (q) (hq : q ∈ Q.axisSet S) :
    (p.1=q.1 ∨ p.1=q.1⁻¹) ∧ (p.2=q.2 ∨ p.2= -q.2) := by
  obtain ⟨hp,hp'⟩ := mem_filter.mp hp
  obtain ⟨hq,hq'⟩ := mem_filter.mp hq
  have hx := r.xn p hp
  have hz := r.xn q hq
  have hy := r.yn p hp
  have ht := r.yn q hq
  have he := Q.axis_unit hy (r.law p hp) hp'
  have hf := Q.axis_unit ht (r.law q hq) hq'
  constructor
  · have h := mul_right_cancel₀ (right_ne_zero_of_mul (he.trans_ne one_ne_zero))
      (he.trans hf.symm)
    have hk : (p.1-q.1)*(p.1*q.1-1)=0 := by
      unfold P at h
      field_simp at h
      linear_combination h
    rcases mul_eq_zero.mp hk with hh|hh
    · exact .inl (sub_eq_zero.mp hh)
    exact .inr (eq_inv_of_mul_eq_one_left (sub_eq_zero.mp hh))
  have hu := y_product hy (show p.2 ≠ -p.2 from fun hv => hy (neg_eq_self.mp hv.symm))
    (r.law p hp) hp'
  have hv := y_product ht (show q.2 ≠ -q.2 from fun hw => ht (neg_eq_self.mp hw.symm))
    (r.law q hq) hq'
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  linear_combination hu-hv

theorem axis_card : (Q.axisSet S).card ≤ 4 := by
  rcases (Q.axisSet S).eq_empty_or_nonempty with he|⟨q,hq⟩
  · simp [he]
  have hs : Q.axisSet S ⊆ ({q.1,q.1⁻¹} ×ˢ {q.2,-q.2}) := by
    intro p hp
    simp only [mem_product,mem_insert,mem_singleton]
    exact r.axis_cases p hp q hq
  apply (card_le_card hs).trans
  rw [card_product]
  exact Nat.mul_le_mul (card_le_two ..) (card_le_two ..)

theorem small_axis (hu : u^(4*h) ≠ 1) : (Q.axisSet S).card ≤ 2 := by
  rcases (Q.axisSet S).eq_empty_or_nonempty with he|⟨q,hq⟩
  · simp [he]
  have hs : Q.axisSet S ⊆ ({q.1} ×ˢ {q.2,-q.2}) := by
    intro p hp
    simp only [mem_product,mem_insert,mem_singleton]
    obtain ⟨hx,hy⟩ := r.axis_cases p hp q hq
    exact ⟨hx.resolve_right (fun h' =>
      r.no_inverse hu p (mem_filter.mp hp).1 q (mem_filter.mp hq).1 (congrArg (·^2) h')),hy⟩
  apply (card_le_card hs).trans
  rw [card_product,card_singleton,one_mul]
  exact card_le_two ..

theorem empty_axis (hn : ¬ Q.Aligned h v) : Q.axisSet S = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro p hp
  exact r.no_axis hn p (mem_filter.mp hp).1 (mem_filter.mp hp).2

end Row

theorem empty_both (hn : ¬ Q.Joint S) : Q.bothSet S = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro p hp
  exact hn ⟨p,(mem_filter.mp hp).1,(mem_filter.mp hp).2⟩

end Dyadic.Quad

end Directions.Biquad
