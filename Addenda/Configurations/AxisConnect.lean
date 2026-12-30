module

public import Addenda.Configurations.AxisNeighbors

/-!
# Every two-by-two partition has a crossing bounded-choice edge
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

theorem other (hB : B.card = 2) (hx : x ∈ B) : ∃ y ∈ B, productOf B = x*y := by
  have h : (B.erase x).card = 1 := by rw [card_erase_of_mem hx,hB]
  obtain ⟨y,hy⟩ := card_eq_one.mp h
  refine ⟨y,erase_subset _ _ (hy.symm ▸ mem_singleton_self y),?_⟩
  rw [productOf,←mul_prod_erase _ _ hx,hy,prod_singleton]

theorem Ref.connect (g : Ref h K (code u) Y v) (q : Pair O A u (-u)) (ha : 5 ≤ A.card)
    (hr : A ⊆ roots h) (he : X ∈ remainder A u) (hb : B ⊆ X) (hc : B.card = 2) :
    ∃ x ∈ B, ∃ y ∈ X \ B, y ∈ options K Y v x := by
  obtain ⟨⟨x,a,f⟩,hi,⟨z,b,k⟩,hj,hl⟩ := g.cross q ha hr he hb hc
  have hmx := mem_rem.mp he
  have hY (a) (ha : a ∈ Y) := unit_ne (roots_unit g.pos (g.sub ha))
  have hX (x) (hx : x ∈ X) := unit_ne (q.unit _ (hmx.1 hx))
  have hv := unit_ne (roots_unit g.pos g.base)
  have hu := unit_ne (roots_unit g.pos (products g.pos (hmx.1.trans hr)))
  simp only [indices,mem_product,mem_univ,and_true,mem_sdiff] at hi hj
  obtain ⟨hx,ha'⟩ := hi
  obtain ⟨⟨hz,hb'⟩,hn⟩ := hj
  have hd : z ∈ X \ B := mem_sdiff.mpr ⟨hz,fun h => hn ⟨h,hb'⟩⟩
  have hx' := hX _ (hb hx)
  have hz' := hX _ hz
  rcases normalize hx' hz' hu hv (hY _ ha') (hY _ hb') hl with h₁|h₂
  · exact ⟨x,hx,z,hd,same g.kp ha' hb' hx' hv (hY _ ha') (hY _ hb') h₁⟩
  obtain ⟨y,hy,h₃⟩ := other hc hx
  obtain ⟨w,hw,h₄⟩ := other (by rw [card_sdiff_of_subset hb,hmx.2.1,hc] : (X \ B).card = 2) hd
  have ht : productOf X = x*y*z*w := by
    rw [mul_assoc (x*y),←h₃,←h₄,productOf,productOf,productOf]
    exact (prod_sdiff hb).symm.trans (mul_comm ..)
  exact ⟨y,hy,w,hw,opposite g.kp ha' hb' hx' hz' (hX _ (hb hy)) hv (hY _ ha') (hY _ hb') h₂ ht⟩

end Frequency

end Trace

end Directions
