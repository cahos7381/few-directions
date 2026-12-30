module

public import Addenda.Configurations.AxisSeparate

/-!
# Support of the signed terms after eliminating the common axis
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


open Frequency

def factor (v : ℂ) (j : Mark) := if j.2 then v/j.1 else j.1

def freq (r v : ℂ) (i : Mark × ℂ) := mon r i.1 * factor v (i.2,i.1.2)

def sign (i : Mark × ℂ) : ℚ := if i.1.2 then 1 else -1

theorem factor_mem (hh : 0 < h) (hy : Y ⊆ roots h) (hv : v ∈ roots h)
    (hi : i ∈ marks Y) : factor v i ∈ roots h := by
  have hx := hy (mem_marks.mp hi)
  unfold factor
  split
  · rw [div_eq_mul_inv]
    exact mul_mem_roots hh hv (inv_mem_roots hh hx)
  exact hx

theorem factor_sum (g : Ref h K p Y v) (r : ℂ) (i : Mark) :
    ∑ y ∈ Y, (sign (i,y):ℂ)*freq r v (i,y) = val p r i * (-(∑ y ∈ Y, y)) := by
  have he := g.eq
  unfold moment at he
  rcases i with ⟨x,_|_⟩
  · simp [sign,freq,factor,val,mul_sum]
  simp [sign,freq,factor,val,←mul_sum,div_eq_mul_inv]
  linear_combination mon r (x,true)*he

theorem support (g : Ref h K p Y v) (S : Finset Mark) (r : ℂ) :
    ∑ i ∈ S ×ˢ Y, (sign i:ℂ)*freq r v i = (∑ i ∈ S, val p r i) * (-(∑ y ∈ Y, y)) := by
  rw [sum_product,sum_congr rfl (fun i _ => factor_sum g r i),←sum_mul]

theorem crossing (g : Ref h K p Y v) (q : Regular X p) (hr : X ⊆ roots h)
    (hs : S ⊆ marks X) (hn : 0 < S.card) (ht : S.card < 8) :
    ∃ i ∈ S ×ˢ Y, ∃ j ∈ (marks X ×ˢ Y) \ (S ×ˢ Y),
      (freq (productOf X) v j / freq (productOf X) v i)^K = 1 := by
  have hc : (marks X ×ˢ Y).card = 8*Y.card := by rw [card_product,mark_size,q.size]
  apply link (weight := sign) g.pos (hc.symm ▸ g.cover)
  · rintro ⟨i,y⟩ h
    obtain ⟨hi,hy⟩ := mem_product.mp h
    exact mul_mem_roots g.pos (mon_mem g.pos hr (products g.pos hr) hi)
      (factor_mem g.pos g.sub g.base (mem_marks.mpr hy))
  · rw [support g,q.full,zero_mul]
  · exact product_subset_product hs (Subset.refl _)
  rw [support g]
  exact mul_ne_zero (q.minimal hs hn ht) (neg_ne_zero.mpr g.ne)

end Atoms

end Trace

end Directions
