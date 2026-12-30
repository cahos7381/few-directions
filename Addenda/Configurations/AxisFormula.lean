module

public import Addenda.Configurations.AxisOverlap

/-!
# Exact decomposition of the six-point traces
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

theorem Pair.union_split (q : Pair O A u (-u)) (ha : 5 ≤ A.card) :
    (quadruples A u (-u)).filter (fun X => splitQuad X (code u)) =
      balanced A ∪ paired A (code u) := by
  ext X
  simp only [quadruples,balanced,paired,mem_filter,mem_powersetCard,mem_union]
  constructor
  · rintro ⟨⟨hs,_⟩,hm|hm⟩
    · exact Or.inl ⟨hs,hm⟩
    exact Or.inr ⟨hs,hm⟩
  rintro (⟨hs,hm⟩|⟨hs,hm⟩)
  · exact ⟨⟨hs,q.from_split ha hs.1 hs.2 (Or.inl hm)⟩,Or.inl hm⟩
  exact ⟨⟨hs,q.from_split ha hs.1 hs.2 (Or.inr hm)⟩,Or.inr hm⟩

theorem Pair.decompose (q : Pair O A u (-u)) (ha : 7 ≤ A.card) (he : O \ A = {u,-u}) :
    count O 6 + (overlap A (code u)).card =
      (diameters A).card.choose 2 + (edges A (code u)).card.choose 2 + (remainder A u).card := by
  have hf := q.full (by omega) he
  rw [hf.six_eq q.gen ha he q.diff]
  have hi := card_union_add_card_inter (balanced A) (paired A (code u))
  rw [balanced_card q.zero,paired_card q.zero] at hi
  have ht := card_filter_add_card_filter_not (s := quadruples A u (-u)) (fun X => splitQuad X (code u))
  rw [q.union_split (by omega)] at ht
  unfold overlap remainder
  omega

theorem Pair.decompose_core (q : Pair O A u (-u)) (ha : 7 ≤ A.card) (he : O \ A = {u,-u}) :
    2*count O 6 + (edges (core A) (code u)).card =
      2*((diameters A).card.choose 2 + (edges A (code u)).card.choose 2 + (remainder A u).card) := by
  rw [←q.decompose ha he,←q.overlap_card,mul_add]

theorem Pair.central (q : Pair O A u (-u)) (ha : 7 ≤ A.card) (he : O \ A = {u,-u}) :
    (diameters A).card.choose 2 ≤ count O 6 := by
  rw [q.formula ha he]
  omega

theorem empty_edges (hh : 0 < h) (he : Even h) (hr : A ⊆ roots h) (hp : p ∉ roots h) :
    edges A p = ∅ := by
  apply eq_empty_of_forall_notMem
  intro X hx
  have hm := mem_edges.mp hx
  have ht := Moving.neg_root hh he (products hh (hm.1.trans hr))
  rw [hm.2.2,neg_neg] at ht
  exact hp ht

theorem Pair.new_axis (q : Pair O A u (-u)) (ha : 7 ≤ A.card) (he : O \ A = {u,-u})
    (hh : 0 < h) (hv : Even h) (hr : A ⊆ roots h) (hp : code u ∉ roots h) :
    count O 6 = (diameters A).card.choose 2 + (remainder A u).card := by
  have ht := q.decompose_core ha he
  rw [empty_edges hh hv ((core_sub A).trans hr) hp,empty_edges hh hv hr hp,card_empty] at ht
  simp at ht
  omega

end Trace

end Directions
