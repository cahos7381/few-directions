module

public import Addenda.Asymptotics.BadShort

/-!
# Eliminating a prescribed axis with at most twenty-four signed frequencies
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners Trim LinearBound
open scoped Classical

namespace Tangencies

open Atoms Frequency
variable {O P A B X Y : Finset ℂ} {h n m k j d K : ℕ} {S T : Finset Mark}
variable {p q u v r x y z t w : ℂ} {a b c : Mark} {W : ℂ → ℕ}

def coef (W : ℂ → ℕ) (i : Mark × ℂ) : ℚ := W i.1.1 * sign i

theorem expand_sum (g : Ref h K p Y v) (S : Finset Mark) (r : ℂ) (W : ℂ → ℕ) :
    ∑ i ∈ S ×ˢ Y, (coef W i:ℂ)*freq r v i =
      (∑ i ∈ S, bill p r W i) * (-(∑ y ∈ Y, y)) := by
  rw [sum_product,Finset.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  simp only [coef,Rat.cast_mul,Rat.cast_natCast,mul_assoc,←mul_sum,factor_sum g,bill]

theorem link_cut (g : Ref h K p Y v) (b : Packet X p r W) (hs : S ⊆ marks X)
    (hp : 0 < S.card) (ht : S.card < (marks X).card) (hx : X ⊆ roots h) (hr : r ∈ roots h)
    (hk : covers k (6*Y.card)) :
    ∃ i ∈ S ×ˢ Y, ∃ j ∈ (marks X ×ˢ Y) \ (S ×ˢ Y), (freq r v j / freq r v i)^k = 1 := by
  have hc : (marks X ×ˢ Y).card ≤ 6*Y.card := by
    rw [card_product,mark_size]
    exact Nat.mul_le_mul_right _ (by have := b.size;omega)
  apply link (weight := coef W) g.pos (fun t ht hp => hk _ ht (hp.trans hc))
  · rintro ⟨i,y⟩ hi
    obtain ⟨hi,hy⟩ := mem_product.mp hi
    exact mul_mem_roots g.pos (mon_mem g.pos hx hr hi)
      (factor_mem g.pos g.sub g.base (mem_marks.mpr hy))
  · rw [expand_sum g,b.full,zero_mul]
  · exact product_subset_product hs (Subset.refl _)
  rw [expand_sum g]
  exact mul_ne_zero (b.minimal hs hp ht) (neg_ne_zero.mpr g.ne)

end Tangencies

end Trace

end Directions
