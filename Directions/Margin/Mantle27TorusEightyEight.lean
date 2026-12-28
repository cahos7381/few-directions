module

public import Directions.Margin.Mantle27TorusDiamond

/-!
# At most 88 torsion pairs on products of quadratics
-/

@[expose] public section
noncomputable section
open Finset Polynomial
open scoped Classical

namespace Directions.Biquad
open Directions.Torsion

variable {a b c d e f D : ℂ} {h : ℕ} {S : Finset (ℂ × ℂ)}

def foldPair (p : ℂ × ℂ) : ℂ × ℂ := (p.1*p.2,p.1/p.2)

theorem fold_arcs (hh : 0 < h) (ha : Arcs S Prod.fst Prod.snd h) :
    Arcs (S.image foldPair) Prod.fst Prod.snd h := by
  obtain ⟨u,v,hu,hv,hsc⟩ := ha.scales
  refine ⟨?_,?_,u*v,u/v,mul_ne_zero hu hv,div_ne_zero hu hv,?_⟩
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    simp [foldPair,ha.left q hq,ha.right q hq]
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    simp [foldPair,ha.left q hq,ha.right q hq]
  intro p hp
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
  obtain ⟨h₁,h₂⟩ := hsc q hq
  simp only [foldPair]
  constructor
  · rw [mul_mul_mul_comm]
    exact mul_mem_roots hh h₁ h₂
  rw [div_mul_div_comm,div_eq_mul_inv]
  exact mul_mem_roots hh h₁ (inv_mem_roots hh h₂)

theorem fold_card (ha : Arcs S Prod.fst Prod.snd h) :
    S.card ≤ (S.image foldPair).card*2 := by
  rw [card_eq_sum_card_image foldPair S]
  rw [← Finset.sum_const_nat (s:=S.image foldPair) (f:=fun _ => 2) (m:=2) (by simp)]
  apply sum_le_sum
  intro t _
  let W : ℂ[X] := X^2-C (t.1*t.2)
  have hw : W.natDegree = 2 := by
    rw [show W = C 1*X^2+C 0*X+C (-(t.1*t.2)) by simp [W,sub_eq_add_neg]]
    exact natDegree_quadratic one_ne_zero
  have hn : W ≠ 0 := by
    intro e
    rw [e,natDegree_zero] at hw
    omega
  apply le_trans _ hw.le
  apply few_zeros (x:=Prod.fst) W hn
  · intro p hp q hq h
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    obtain ⟨hq,hf⟩ := mem_filter.mp hq
    have hm : p.1*p.2 = q.1*q.2 := congrArg Prod.fst (he.trans hf.symm)
    rw [h] at hm
    exact Prod.ext h (mul_left_cancel₀ (unit_ne (ha.left q hq)) hm)
  intro p hp
  obtain ⟨hs,rfl⟩ := mem_filter.mp hp
  have hy := unit_ne (ha.right p hs)
  simp only [W,eval_sub,eval_pow,eval_X,eval_C,foldPair]
  field_simp
  ring

/-- The same bound holds for independently rotated regular polygons. -/
theorem torsion_arcs_88 (hh : 0 < h)
    (ha : a ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (hf : f ≠ 0) (hD : D ≠ 0)
    (hArc : Arcs S Prod.fst Prod.snd h)
    (hPQ : ∀ p ∈ S, (a*p.1^2+b*p.1+c)*(d*p.2^2+e*p.2+f) = D*p.1*p.2) :
    S.card ≤ 88 := by
  by_cases hs : b ≠ 0 ∨ e ≠ 0
  · exact rectangle_bound hh ha hc hd hf hD hs hArc hPQ
  push Not at hs
  obtain ⟨rfl,rfl⟩ := hs
  have ht : (S.image foldPair).card ≤ 44 := by
    apply diamond_bound (a:=a*d) hh (mul_ne_zero hc hf) (mul_ne_zero ha hf)
      (mul_ne_zero hc hd) hD (fold_arcs hh hArc)
    intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    have hy := unit_ne (hArc.right q hq)
    have h := hPQ q hq
    simp only [foldPair]
    field_simp
    linear_combination q.1*h
  exact (fold_card hArc).trans (by omega)

/-- The bound counts ordered pairs, without requiring either projection to be injective. -/
theorem torsion_pairs_88 (hh : 0 < h)
    (ha : a ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (hf : f ≠ 0) (hD : D ≠ 0)
    (hx : ∀ p ∈ S, p.1 ∈ Directions.roots h) (hy : ∀ p ∈ S, p.2 ∈ Directions.roots h)
    (hPQ : ∀ p ∈ S, (a*p.1^2+b*p.1+c)*(d*p.2^2+e*p.2+f) = D*p.1*p.2) :
    S.card ≤ 88 :=
  torsion_arcs_88 hh ha hc hd hf hD (Arcs.of_roots hh hx hy) hPQ

end Directions.Biquad
