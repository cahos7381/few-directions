/-
Few Directions Project. Apache-2.0.
-/
module

public import Lehmer31.ComplexTower.CGTowerLayers

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Fibrewise translation for overlapping complex digit sums. -/

namespace ComplexGap

namespace Tower

variable {q x : ℂ} {n j m i : ℕ}

/-- The other digits can be frozen even when the word is not unique. -/
theorem fibre (hx : x ∈ digits m q n) (hj : j < n) :
    ∃ t<m, ∀ i<m, x + ((i:ℂ) - t) * q^j ∈ digits m q n := by
  induction n generalizing x j with
  | zero => omega
  | succ n ih =>
    obtain ⟨s,hs,y,hy,rfl⟩ := digit_mem.mp hx
    cases j with
    | zero =>
      refine ⟨s,hs,fun i hi => digit_mem.mpr ⟨i,hi,y,hy,?_⟩⟩
      ring
    | succ j =>
      obtain ⟨t,ht,h⟩ := ih hy (j:=j) (by omega)
      refine ⟨t,ht,fun i hi => digit_mem.mpr ⟨s,hs,_,h i hi,?_⟩⟩
      ring

theorem backwards (hj : j < n)
    (hx : x ∈ (digits m q n).image (· + q^j) \ digits m q n)
    (hi : i < m) : x - ((i:ℂ)+1) * q^j ∈ digits m q n := by
  obtain ⟨hx,hmiss⟩ := mem_sdiff.mp hx
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
  obtain ⟨t,ht,h⟩ := fibre hz hj
  have hl : ¬ t+1<m := by
    intro hs
    apply hmiss
    simpa using h (t+1) hs
  have he : z + q^j - ((i:ℂ)+1)*q^j = z + (↑(t-i)-(t:ℂ))*q^j := by
    rw [Nat.cast_sub (show i ≤ t by omega)]
    ring
  rw [he]
  exact h _ (by omega)

/-- Distinct exposed ends have disjoint predecessor intervals. -/
theorem fibre_card (q : ℂ) (m : ℕ) (hj : j < n) :
    m * ((digits m q n).image (· + q^j) \ digits m q n).card ≤ (digits m q n).card := by
  let B := (digits m q n).image (· + q^j) \ digits m q n
  let f (p : ℕ × ℂ) := p.2 - ((p.1:ℂ)+1) * q^j
  have hsep (i l : ℕ) (x y : ℂ) (hl : l < m) (hx : x ∈ B) (hy : y ∈ B)
      (he : f (i,x) = f (l,y)) : ¬ i < l := by
    intro hil
    apply (mem_sdiff.mp hx).2
    have he' : x = y - ((↑(l-(i+1)):ℂ)+1) * q^j := by
      rw [Nat.cast_sub (show i+1 ≤ l by omega),Nat.cast_add,Nat.cast_one]
      change x - ((i:ℂ)+1)*q^j = y - ((l:ℂ)+1)*q^j at he
      linear_combination he
    rw [he']
    exact backwards hj hy (by omega)
  have hu : (range m ×ˢ B).card ≤ (digits m q n).card := by
    apply card_le_card_of_injOn f
    · rintro ⟨i,x⟩ hp
      obtain ⟨hi,hx⟩ := mem_product.mp hp
      exact backwards hj hx (mem_range.mp hi)
    rintro ⟨i,x⟩ hi ⟨l,y⟩ hl he
    obtain ⟨hi,hx⟩ := mem_product.mp hi
    obtain ⟨hl,hy⟩ := mem_product.mp hl
    have ha := hsep i l x y (mem_range.mp hl) hx hy he
    have hb := hsep l i y x (mem_range.mp hi) hy hx he.symm
    have : i=l := by omega
    subst l
    simpa [f] using he
  rwa [card_product,card_range] at hu

theorem translate_budget (s : ℕ) (hq : q ≠ 0) (hn : 0 < n) :
    let A := layers q (digits (n*s) q n) n
    s * (A.image (· + 1) \ A).card ≤ A.card := by
  let Y := digits ((n*s)) q n
  let A := layers q Y n
  let U (j : ℕ) := (Y.image (· + q^j) \ Y).image fun t => t/q^j
  have hs : A.image (· + 1) \ A ⊆ (range n).biUnion U := by
    intro x hx
    obtain ⟨hx,hm⟩ := mem_sdiff.mp hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,y,hy,rfl⟩ := mem_layers.mp hz
    have he : (y+q^j)/q^j = y/q^j+1 := by rw [add_div,div_self (pow_ne_zero _ hq)]
    refine mem_biUnion.mpr ⟨j,mem_range.mpr hj,mem_image.mpr ⟨_,mem_sdiff.mpr
      ⟨mem_image_of_mem _ hy,fun h => hm (mem_layers.mpr ⟨j,hj,_,h,he⟩)⟩,he⟩⟩
  have hv (j : ℕ) (hj : j ∈ range n) : (n*s) * (U j).card ≤ Y.card :=
    (Nat.mul_le_mul_left _ card_image_le).trans (fibre_card q _ (mem_range.mp hj))
  apply le_trans _ (card_le_card (seed_subset q Y hn))
  apply Nat.le_of_mul_le_mul_left _ hn
  change n * (s * (A.image (· + 1) \ A).card) ≤ n * Y.card
  calc
    _ = (n*s) * (A.image (· + 1) \ A).card := by rw [mul_assoc]
    _ ≤ (n*s) * ∑ j∈range n, (U j).card :=
      Nat.mul_le_mul_left _ ((card_le_card hs).trans card_biUnion_le)
    _ = ∑ j∈range n, (n*s) * (U j).card := by rw [mul_sum]
    _ ≤ ∑ _j∈range n, Y.card := sum_le_sum hv
    _ = _ := by rw [sum_const,card_range,smul_eq_mul]

end Tower

end ComplexGap

end Directions.Critical
