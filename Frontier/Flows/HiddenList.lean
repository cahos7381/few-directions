/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.HiddenQuadratic

/-!
# A finite set of possible hidden slopes
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Hidden


abbrev Triple := ℝ × ℝ × ℝ

def triples (W : Finset ℝ) : Finset Triple := W ×ˢ (W ×ˢ W)

def candidates (D : Finset ℝ) (e : Triple × Triple) : Finset ℝ :=
  let f := quad e.1.1 e.1.2.1 e.1.2.2 e.2.1 e.2.2.1 e.2.2.2
  D.filter fun d => f e.2.1 ≠ 0 ∧ f d = 0

def allowed (D W : Finset ℝ) : Finset ℝ :=
  (triples W).image (fun e => para e.1 e.2.1 e.2.2) ∪
    ((triples W) ×ˢ (triples W)).biUnion (candidates D)

variable {D W : Finset ℝ} {r s t a b c d : ℝ} {M : ℕ}

theorem candidates_bound (D : Finset ℝ) (e : Triple × Triple) :
    (candidates D e).card ≤ 2 := by
  by_cases h : (candidates D e).Nonempty
  · obtain ⟨z,hz⟩ := h
    exact quad_few (mem_filter.mp hz).2.1 (fun _ hx => (mem_filter.mp hx).2.2)
  rw [not_nonempty_iff_eq_empty.mp h,card_empty]
  decide

def price (M : ℕ) : ℕ := M^3+2*M^6

theorem allowed_bound (D : Finset ℝ) (h : W.card ≤ M) :
    (allowed D W).card ≤ price M := by
  have ht : (triples W).card ≤ M^3 := by
    rw [triples,card_product,card_product,←mul_assoc,←sq,←pow_succ]
    exact Nat.pow_le_pow_left h _
  apply (card_union_le _ _).trans
  apply Nat.add_le_add (card_image_le.trans ht)
  apply card_biUnion_le.trans
  apply (sum_le_sum (fun e _ => candidates_bound D e)).trans
  rw [sum_const,smul_eq_mul,card_product]
  exact (Nat.mul_le_mul_right 2 (Nat.mul_le_mul ht ht)).trans_eq (by ring)

theorem triple_mem (hr : r ∈ W) (hs : s ∈ W) (ht : t ∈ W) :
    (r,s,t) ∈ triples W := mem_product.mpr ⟨hr,mem_product.mpr ⟨hs,ht⟩⟩

theorem para_mem (D : Finset ℝ) (hr : r ∈ W) (ha : a ∈ W) (hb : b ∈ W)
    (he : d = para r a b) : d ∈ allowed D W :=
  mem_union.mpr (.inl (mem_image.mpr ⟨_,triple_mem hr ha hb,he.symm⟩))

theorem pencil_mem (hd : d ∈ D) (hr : r ∈ W) (hs : s ∈ W) (ht : t ∈ W)
    (ha : a ∈ W) (hb : b ∈ W) (hc : c ∈ W)
    (hh : quad r s t a b c a ≠ 0) (he : quad r s t a b c d = 0) :
    d ∈ allowed D W :=
  mem_union.mpr (.inr (mem_biUnion.mpr ⟨((r,s,t),(a,b,c)),mem_product.mpr
    ⟨triple_mem hr hs ht,triple_mem ha hb hc⟩,mem_filter.mpr ⟨hd,hh,he⟩⟩))

end Directions.BandGap.Lift.Hidden
