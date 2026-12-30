module

public import Addenda.Configurations.AxisSum

/-!
# Eliminating the axis with a reference relation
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

namespace Frequency

variable {K : ℕ} {i j : ℂ × ℂ × Bool}

/-- The reference can be one root for a polygon direction or a fixed
nonsymmetric quadrangle for an arbitrary direction. -/
structure Ref (h K : ℕ) (p : ℂ) (Y : Finset ℂ) (v : ℂ) : Prop where
  pos : 0 < h
  kp : 0 < K
  sub : Y ⊆ roots h
  base : v ∈ roots h
  cover : covers K (8*Y.card)
  eq : moment Y p v = 0
  ne : (∑ y ∈ Y, y) ≠ 0

def indices (B Y : Finset ℂ) := B ×ˢ (Y ×ˢ (univ : Finset Bool))

def term (r v : ℂ) (i : ℂ × ℂ × Bool) :=
  if i.2.2 then i.1*v/i.2.1 else r*i.2.1/i.1

def coeff (i : ℂ × ℂ × Bool) : ℚ := if i.2.2 then 1 else -1

theorem expression (B Y : Finset ℂ) (r v p : ℂ) :
    ∑ i ∈ indices B Y, (coeff i:ℂ)*term r v i =
      moment Y p v * (∑ x ∈ B, x) - moment B p r * (∑ y ∈ Y, y) := by
  let f := fun x : ℂ => x*v*(∑ y ∈ Y, y⁻¹) - r*x⁻¹*(∑ y ∈ Y, y)
  have h (x : ℂ) (_ : x ∈ B) :
      ∑ z ∈ Y ×ˢ (univ : Finset Bool), (coeff (x,z):ℂ)*term r v (x,z) = f x := by
    rw [sum_product]
    unfold f
    rw [mul_sum,mul_sum,←sum_sub_distrib]
    refine sum_congr rfl fun y _ => ?_
    rw [Fintype.sum_bool]
    simp [coeff,term,div_eq_mul_inv];ring
  rw [indices,sum_product,sum_congr rfl h]
  unfold f moment
  rw [sum_sub_distrib,←sum_mul,←sum_mul,←sum_mul,←mul_sum]
  ring

theorem term_mem (hh : 0 < h) (hx : X ⊆ roots h) (hy : Y ⊆ roots h)
    (hr : r ∈ roots h) (hv : v ∈ roots h) (hi : i ∈ indices X Y) :
    term r v i ∈ roots h := by
  obtain ⟨hx',hy'⟩ := mem_product.mp hi
  obtain ⟨hy',_⟩ := mem_product.mp hy'
  rw [term]
  split <;> rw [div_eq_mul_inv]
  · exact mul_mem_roots hh (mul_mem_roots hh (hx hx') hv) (inv_mem_roots hh (hy hy'))
  exact mul_mem_roots hh (mul_mem_roots hh hr (hy hy')) (inv_mem_roots hh (hx hx'))

theorem Ref.cross (g : Ref h K (code u) Y v)
    (q : Pair O A u (-u)) (ha : 5 ≤ A.card) (hr : A ⊆ roots h)
    (he : X ∈ remainder A u) (hb : B ⊆ X) (hc : B.card = 2) :
    ∃ i ∈ indices B Y, ∃ j ∈ indices X Y \ indices B Y,
      (term (productOf X) v j / term (productOf X) v i)^K = 1 := by
  have hx := (mem_rem.mp he).1.trans hr
  have hh : (indices X Y).card = 8*Y.card := by
    simp only [indices,card_product,card_univ,Fintype.card_bool,(mem_rem.mp he).2.1]
    ring
  apply link (weight := coeff) g.pos (hh.symm ▸ g.cover)
    (fun _ hi => term_mem g.pos hx g.sub (products g.pos hx) g.base hi)
  · rw [expression _ _ _ _ (code u),g.eq,q.whole ha he,zero_mul,zero_mul,sub_zero]
  · exact product_subset_product hb (Subset.refl _)
  rw [expression _ _ _ _ (code u),g.eq,zero_mul,zero_sub]
  exact neg_ne_zero.mpr (mul_ne_zero (q.part ha he hb hc) g.ne)

end Frequency

end Trace

end Directions
